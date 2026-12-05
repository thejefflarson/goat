/* Runs the embedded goat program under WAMR's fast interpreter and reports
   what the board had to spare: heap before and after, and `goat_live_allocs`
   after the run (docs/adr/0019, docs/adr/0029). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "esp_heap_caps.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "wasm_export.h"

#include "natives.h"

extern const uint8_t program_start[] asm("_binary_program_wasm_start");
extern const uint8_t program_end[] asm("_binary_program_wasm_end");

/* Bytes of WAMR operand stack for the program; the embedded call depth bound
   (ADR 0026) is a count, so this is a link-time choice. */
#define WASM_STACK_BYTES (32 * 1024)

static void heap(const char *when)
{
    printf("goat-fw: heap %s: free=%u largest_block=%u min_free=%u total=%u\n", when,
           (unsigned)heap_caps_get_free_size(MALLOC_CAP_8BIT),
           (unsigned)heap_caps_get_largest_free_block(MALLOC_CAP_8BIT),
           (unsigned)heap_caps_get_minimum_free_size(MALLOC_CAP_8BIT),
           (unsigned)heap_caps_get_total_size(MALLOC_CAP_8BIT));
}

static int run(void)
{
    char error[128];
    heap("at boot");

    RuntimeInitArgs args = { 0 };
    args.mem_alloc_type = Alloc_With_Allocator;
    args.mem_alloc_option.allocator.malloc_func = malloc;
    args.mem_alloc_option.allocator.realloc_func = realloc;
    args.mem_alloc_option.allocator.free_func = free;
    if (!wasm_runtime_full_init(&args) || !goat_register_natives()) {
        printf("goat-fw: runtime init failed\n");
        return 1;
    }
    heap("after runtime init");

    /* WAMR may rewrite the module in place, and flash is read-only. */
    size_t size = program_end - program_start;
    uint8_t *wasm = malloc(size);
    if (!wasm) {
        printf("goat-fw: no room for the %u byte module\n", (unsigned)size);
        return 1;
    }
    memcpy(wasm, program_start, size);

    wasm_module_t module = wasm_runtime_load(wasm, size, error, sizeof error);
    if (!module) {
        printf("goat-fw: load failed: %s\n", error);
        return 1;
    }
    wasm_module_inst_t inst =
        wasm_runtime_instantiate(module, WASM_STACK_BYTES, 0, error, sizeof error);
    if (!inst) {
        printf("goat-fw: instantiate failed: %s\n", error);
        return 1;
    }
    heap("after instantiate");

    wasm_exec_env_t env = wasm_runtime_create_exec_env(inst, WASM_STACK_BYTES);
    wasm_function_inst_t entry = wasm_runtime_lookup_function(inst, "goat_entry");
    wasm_function_inst_t live = wasm_runtime_lookup_function(inst, "goat_live_allocs");
    if (!env || !entry || !live) {
        printf("goat-fw: module lacks goat_entry or goat_live_allocs\n");
        return 1;
    }

    printf("goat-fw: running goat_entry (%u byte module)\n", (unsigned)size);
    if (!wasm_runtime_call_wasm(env, entry, 0, NULL)) {
        printf("goat-fw: trap: %s\n", wasm_runtime_get_exception(inst));
        return 1;
    }
    uint32_t result[1] = { 0 };
    if (!wasm_runtime_call_wasm(env, live, 0, result)) {
        printf("goat-fw: goat_live_allocs trapped: %s\n", wasm_runtime_get_exception(inst));
        return 1;
    }
    printf("goat-fw: goat_live_allocs=%u\n", (unsigned)result[0]);
    heap("after run");

    wasm_runtime_destroy_exec_env(env);
    wasm_runtime_deinstantiate(inst);
    wasm_runtime_unload(module);
    wasm_runtime_destroy();
    free(wasm);
    return result[0] == 0 ? 0 : 1;
}

void app_main(void)
{
    int failed = run();
    printf("goat-fw: %s\n", failed ? "FAIL" : "PASS");
    /* Idle rather than return, so a monitor stays attached to a quiet board. */
    for (;;)
        vTaskDelay(portMAX_DELAY);
}

/* Runs a compiled goat module under WAMR's fast interpreter on an RP2040.
   The board is a host of the ADR 0015 contract: gpio, timer and serial are
   registered as raw natives next to the goat.* runtime imports; an Int is an
   i64, a Bool an i32 and a String a pointer to a goat string object. Every cycle reports the measured memory
   budget over the USB serial console. */
#include <stdio.h>
#include <string.h>

#include "hardware/gpio.h"
#include "pico/stdlib.h"
#include "wasm_export.h"

#include "goat_module.h"

#ifndef GOAT_POOL_BYTES
#define GOAT_POOL_BYTES (160 * 1024)
#endif
#ifndef GOAT_STACK_BYTES
#define GOAT_STACK_BYTES 4096
#endif

/* Where a goat string object keeps its length and its bytes (docs/mir.md). */
#define STR_LEN 8
#define STR_BYTES 12

extern char __StackBottom, __StackTop;
extern char __bss_end__, __HeapLimit;

static uint8_t pool[GOAT_POOL_BYTES] __attribute__((aligned(8)));
static uint8_t module_bytes[sizeof goat_module];

static bool sleeping = true;
static uint32_t gpio_ready;

static void
gpio_write(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    uint32_t pin = (uint32_t)args[0];
    if (pin >= NUM_BANK0_GPIOS)
        return;
    if (!(gpio_ready & (1u << pin))) {
        gpio_init(pin);
        gpio_set_dir(pin, GPIO_OUT);
        gpio_ready |= 1u << pin;
    }
    gpio_put(pin, (uint32_t)args[1] != 0);
}

static void
timer_delay(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    if (sleeping)
        sleep_ms((uint32_t)args[0]);
}

static void
timer_millis(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    args[0] = to_ms_since_boot(get_absolute_time());
}

/* The bytes of the goat string object at `at`, or NULL if it is out of bounds. */
static const char *
goat_string(wasm_exec_env_t env, uint32_t at, uint32_t *len)
{
    wasm_module_inst_t inst = wasm_runtime_get_module_inst(env);
    if (!wasm_runtime_validate_app_addr(inst, at + STR_LEN, 4))
        return NULL;
    memcpy(len, wasm_runtime_addr_app_to_native(inst, at + STR_LEN), 4);
    if (!wasm_runtime_validate_app_addr(inst, at + STR_BYTES, *len))
        return NULL;
    return wasm_runtime_addr_app_to_native(inst, at + STR_BYTES);
}

static void
serial_print(wasm_exec_env_t env, uint64_t *args)
{
    uint32_t len;
    const char *text = goat_string(env, (uint32_t)args[0], &len);
    if (text && sleeping)
        printf("goat: %.*s\n", (int)len, text);
}

static double
as_f64(uint64_t slot)
{
    double x;
    memcpy(&x, &slot, sizeof x);
    return x;
}

static void
goat_print_number(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    printf("%g\n", as_f64(args[0]));
}

static void
goat_print_bool(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    printf("%s\n", (uint32_t)args[0] ? "true" : "false");
}

static void
goat_print_int(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    printf("%lld\n", (long long)args[0]);
}

static void
goat_print_string(wasm_exec_env_t env, uint64_t *args)
{
    uint32_t len;
    const char *text = goat_string(env, (uint32_t)args[0], &len);
    if (text)
        printf("%.*s\n", (int)len, text);
}

static void
goat_write_number(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    printf("%g", as_f64(args[0]));
}

static void
goat_write_int(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    printf("%lld", (long long)args[0]);
}

static void
goat_write_string(wasm_exec_env_t env, uint64_t *args)
{
    uint32_t len;
    const char *text = goat_string(env, (uint32_t)args[0], &len);
    if (text)
        printf("%.*s", (int)len, text);
}

static void
goat_write_end(wasm_exec_env_t env, uint64_t *args)
{
    (void)env;
    (void)args;
    printf("\n");
}

static void
goat_trap(wasm_exec_env_t env, uint64_t *args)
{
    static char message[96];
    uint32_t len;
    const char *text = goat_string(env, (uint32_t)args[0], &len);
    snprintf(message, sizeof message, "%.*s", text ? (int)len : 0, text ? text : "");
    wasm_runtime_set_exception(wasm_runtime_get_module_inst(env), message);
}

/* One entry per line, each table named <module>_natives. The signature must
   match the module's import types (i i32, I i64, f f32, F f64), or WAMR leaves
   the import unlinked; wamr/tests/firmware_natives.rs checks them against
   compiled modules. */
static NativeSymbol goat_natives[] = {
    { "print_number", goat_print_number, "(F)", NULL },
    { "print_bool", goat_print_bool, "(i)", NULL },
    { "print_int", goat_print_int, "(I)", NULL },
    { "print_string", goat_print_string, "(i)", NULL },
    { "write_number", goat_write_number, "(F)", NULL },
    { "write_int", goat_write_int, "(I)", NULL },
    { "write_string", goat_write_string, "(i)", NULL },
    { "write_end", goat_write_end, "()", NULL },
    { "trap", goat_trap, "(i)", NULL },
};
static NativeSymbol gpio_natives[] = {
    { "write", gpio_write, "(Ii)", NULL },
};
static NativeSymbol timer_natives[] = {
    { "delay", timer_delay, "(I)", NULL },
    { "millis", timer_millis, "()I", NULL },
};
static NativeSymbol serial_natives[] = {
    { "print", serial_print, "(i)", NULL },
};

#define NATIVES(table) (sizeof(table) / sizeof((table)[0]))

static uint32_t
pool_used(void)
{
    mem_alloc_info_t info;
    wasm_runtime_get_mem_alloc_info(&info);
    return info.total_size - info.total_free_size;
}

static uint32_t
pool_highmark(void)
{
    mem_alloc_info_t info;
    wasm_runtime_get_mem_alloc_info(&info);
    return info.highmark_size;
}

static void
paint_stack(void)
{
    /* Everything below the live frame; main's own frame sits at the top. */
    char *p = &__StackBottom;
    char *top = (char *)__builtin_frame_address(0) - 64;
    while (p < top)
        *p++ = 0x5a;
}

static uint32_t
stack_peak(void)
{
    const char *p = &__StackBottom;
    while (p < &__StackTop && *p == 0x5a)
        p++;
    return (uint32_t)(&__StackTop - p);
}

/* Instantiates the module with the given operand stack and runs the program
   once, leaving the live allocation count in *live. Returns NULL on success,
   otherwise the failure message. */
static const char *
run_once(wasm_module_t module, uint32_t stack_bytes, uint32_t *live, uint32_t *used_after_env)
{
    static char error[128];
    wasm_module_inst_t inst =
        wasm_runtime_instantiate(module, stack_bytes, 0, error, sizeof error);
    if (!inst)
        return error;
    wasm_exec_env_t env = wasm_runtime_create_exec_env(inst, stack_bytes);
    const char *failure = NULL;
    if (!env) {
        failure = "no exec env";
    }
    else {
        if (used_after_env)
            *used_after_env = pool_used();
        wasm_function_inst_t entry = wasm_runtime_lookup_function(inst, "goat_entry");
        wasm_function_inst_t allocs = wasm_runtime_lookup_function(inst, "goat_live_allocs");
        uint32_t argv[1] = { 0 };
        if (!entry || !allocs) {
            failure = "module exports no goat_entry or goat_live_allocs";
        }
        else if (!wasm_runtime_call_wasm(env, entry, 0, NULL)
                 || !wasm_runtime_call_wasm(env, allocs, 0, argv)) {
            failure = wasm_runtime_get_exception(inst);
            if (!failure)
                failure = "trap";
        }
        else {
            *live = argv[0];
        }
        wasm_runtime_destroy_exec_env(env);
    }
    wasm_runtime_deinstantiate(inst);
    return failure;
}

/* The smallest operand stack, in bytes, under which the program still runs. */
static uint32_t
smallest_stack(wasm_module_t module)
{
    sleeping = false;
    uint32_t live;
    for (uint32_t bytes = 128; bytes <= 64 * 1024; bytes *= 2)
        if (!run_once(module, bytes, &live, NULL))
            return bytes;
    return 0;
}

static void
report_ram(void)
{
    printf("goat: ram static=%u bytes, c-heap=%u bytes, pool=%u bytes, c-stack=%u bytes\n",
           (unsigned)(&__bss_end__ - (char *)0x20000000),
           (unsigned)(&__HeapLimit - &__bss_end__), (unsigned)sizeof pool,
           (unsigned)(&__StackTop - &__StackBottom));
}

int
main(void)
{
    stdio_init_all();
    for (int i = 0; i < 50 && !stdio_usb_connected(); i++)
        sleep_ms(100);
    paint_stack();

    printf("goat: rp2040 boot, module %u bytes\n", (unsigned)sizeof goat_module);
    report_ram();

    RuntimeInitArgs init = { 0 };
    init.mem_alloc_type = Alloc_With_Pool;
    init.mem_alloc_option.pool.heap_buf = pool;
    init.mem_alloc_option.pool.heap_size = sizeof pool;
    if (!wasm_runtime_full_init(&init)) {
        printf("goat: runtime init failed\n");
        for (;;)
            sleep_ms(1000);
    }
    if (!wasm_runtime_register_natives_raw("goat", goat_natives, NATIVES(goat_natives))
        || !wasm_runtime_register_natives_raw("gpio", gpio_natives, NATIVES(gpio_natives))
        || !wasm_runtime_register_natives_raw("timer", timer_natives, NATIVES(timer_natives))
        || !wasm_runtime_register_natives_raw("serial", serial_natives, NATIVES(serial_natives))) {
        printf("goat: registering natives failed\n");
        for (;;)
            sleep_ms(1000);
    }
    uint32_t after_init = pool_used();

    memcpy(module_bytes, goat_module, sizeof goat_module);
    char error[128];
    wasm_module_t module = wasm_runtime_load(module_bytes, sizeof module_bytes, error, sizeof error);
    if (!module) {
        printf("goat: load failed: %s\n", error);
        for (;;)
            sleep_ms(1000);
    }
    uint32_t after_load = pool_used();

    uint32_t live = 0, after_env = 0;
    const char *failure = run_once(module, GOAT_STACK_BYTES, &live, &after_env);
    printf("goat: pool used init=%u load=%u instance+env=%u highmark=%u of %u\n",
           (unsigned)after_init, (unsigned)after_load, (unsigned)after_env,
           (unsigned)pool_highmark(), (unsigned)sizeof pool);
    printf("goat: first run %s live=%u (operand stack %u bytes), c-stack peak %u of %u\n",
           failure ? failure : "ok", (unsigned)live, (unsigned)GOAT_STACK_BYTES,
           (unsigned)stack_peak(), (unsigned)(&__StackTop - &__StackBottom));
    printf("goat: smallest operand stack that runs the program: %u bytes\n",
           (unsigned)smallest_stack(module));
    sleeping = true;

    for (uint32_t cycle = 1;; cycle++) {
        failure = run_once(module, GOAT_STACK_BYTES, &live, NULL);
        printf("goat: cycle %u %s live=%u pool-highmark=%u c-stack-peak=%u\n", (unsigned)cycle,
               failure ? failure : "ok", (unsigned)live, (unsigned)pool_highmark(),
               (unsigned)stack_peak());
        sleep_ms(2000);
    }
}

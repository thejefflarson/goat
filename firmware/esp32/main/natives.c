#include "natives.h"

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "driver/gpio.h"
#include "esp_timer.h"
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "wasm_export.h"

/* Raw natives: WAMR hands each one its arguments as 64-bit slots and takes a
   result back in slot 0, the way wamr/src/lib.rs does. The `invokeNative`
   the vendored copy ships is the portable C one, which does not pack
   arguments the way RISC-V's registers need, so a typed signature would
   misread them. A foreign `Int` is an i64 slot on every profile. */
typedef uint64_t slots_t;

#define STR_LEN 8
#define STR_BYTES 12

static void fail(wasm_exec_env_t env, const char *message)
{
    wasm_runtime_set_exception(wasm_runtime_get_module_inst(env), message);
}

/* The bytes of the goat string object at app address `ptr` (docs/mir.md). */
static bool read_string(wasm_exec_env_t env, uint32_t ptr, const char **text, uint32_t *len)
{
    wasm_module_inst_t inst = wasm_runtime_get_module_inst(env);
    if (!wasm_runtime_validate_app_addr(inst, (uint64_t)ptr + STR_LEN, 4)) {
        fail(env, "string out of bounds");
        return false;
    }
    memcpy(len, wasm_runtime_addr_app_to_native(inst, (uint64_t)ptr + STR_LEN), 4);
    if (!wasm_runtime_validate_app_addr(inst, (uint64_t)ptr + STR_BYTES, *len)) {
        fail(env, "string out of bounds");
        return false;
    }
    *text = wasm_runtime_addr_app_to_native(inst, (uint64_t)ptr + STR_BYTES);
    return true;
}

static void write_string(wasm_exec_env_t env, slots_t *s)
{
    const char *text;
    uint32_t len;
    if (read_string(env, (uint32_t)s[0], &text, &len))
        printf("%.*s", (int)len, text);
}

static void print_string(wasm_exec_env_t env, slots_t *s)
{
    write_string(env, s);
    putchar('\n');
}

/* The text goat::format_number produces: an integral value without a
   fraction, anything else to 15 significant digits. */
static void write_number(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    double x;
    memcpy(&x, s, sizeof x);
    if (x > -1e18 && x < 1e18 && x == (double)(int64_t)x)
        printf("%" PRId64, (int64_t)x);
    else
        printf("%.15g", x);
}

static void print_number(wasm_exec_env_t env, slots_t *s)
{
    write_number(env, s);
    putchar('\n');
}

static void write_int(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    printf("%" PRId64, (int64_t)s[0]);
}

static void print_int(wasm_exec_env_t env, slots_t *s)
{
    write_int(env, s);
    putchar('\n');
}

static void print_bool(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    puts((uint32_t)s[0] ? "true" : "false");
}

static void write_end(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    (void)s;
    putchar('\n');
}

static void trap(wasm_exec_env_t env, slots_t *s)
{
    const char *text;
    uint32_t len;
    if (!read_string(env, (uint32_t)s[0], &text, &len))
        return;
    char message[96];
    snprintf(message, sizeof message, "%.*s", (int)len, text);
    fail(env, message);
}

static uint64_t configured_pins;

static void gpio_write(wasm_exec_env_t env, slots_t *s)
{
    int64_t pin = (int64_t)s[0];
    if (pin < 0 || pin >= 64 || !GPIO_IS_VALID_OUTPUT_GPIO(pin)) {
        char message[48];
        snprintf(message, sizeof message, "gpio.write: pin %" PRId64 " is not an output", pin);
        fail(env, message);
        return;
    }
    if (!(configured_pins >> pin & 1)) {
        gpio_reset_pin(pin);
        gpio_set_direction(pin, GPIO_MODE_OUTPUT);
        configured_pins |= 1ULL << pin;
    }
    gpio_set_level(pin, (uint32_t)s[1] != 0);
}

static void timer_delay(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    int64_t ms = (int64_t)s[0];
    if (ms > 0)
        vTaskDelay(pdMS_TO_TICKS((uint32_t)ms));
}

static void timer_millis(wasm_exec_env_t env, slots_t *s)
{
    (void)env;
    s[0] = (uint64_t)(esp_timer_get_time() / 1000);
}

#define NATIVE(name, fn) { name, fn, NULL, NULL }

int goat_register_natives(void)
{
    static NativeSymbol goat[] = {
        NATIVE("print_number", print_number),
        NATIVE("print_bool", print_bool),
        NATIVE("print_int", print_int),
        NATIVE("print_string", print_string),
        NATIVE("write_number", write_number),
        NATIVE("write_int", write_int),
        NATIVE("write_string", write_string),
        NATIVE("write_end", write_end),
        NATIVE("trap", trap),
    };
    static NativeSymbol gpio[] = { NATIVE("write", gpio_write) };
    static NativeSymbol timer[] = {
        NATIVE("delay", timer_delay),
        NATIVE("millis", timer_millis),
    };
    static NativeSymbol serial[] = { NATIVE("print", print_string) };

    return wasm_runtime_register_natives_raw("goat", goat, sizeof goat / sizeof *goat)
        && wasm_runtime_register_natives_raw("gpio", gpio, 1)
        && wasm_runtime_register_natives_raw("timer", timer, 2)
        && wasm_runtime_register_natives_raw("serial", serial, 1);
}

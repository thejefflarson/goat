cmake_minimum_required(VERSION 3.13)

set(PICO_BOARD adafruit_feather_rp2040)
include($ENV{PICO_SDK_PATH}/pico_sdk_init.cmake)

project(goat_rp2040 C CXX ASM)
pico_sdk_init()

set(GOAT_WASM "" CACHE FILEPATH "The compiled goat module the firmware runs")
if(NOT EXISTS "${GOAT_WASM}")
  message(FATAL_ERROR "set -DGOAT_WASM to a module built with goat build --target embedded --board rp2040")
endif()

# The module as a C array, regenerated whenever the .wasm changes.
set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${GOAT_WASM}")
file(READ "${GOAT_WASM}" module_hex HEX)
string(REGEX REPLACE "([0-9a-f][0-9a-f])" "0x\\1," module_bytes "${module_hex}")
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/goat_module.h"
  "static const unsigned char goat_module[] = {${module_bytes}};\n")

set(FIRMWARE "${CMAKE_CURRENT_LIST_DIR}/..")
set(CORE "${FIRMWARE}/../wamr/vendor/wasm-micro-runtime/core")

file(STRINGS "${FIRMWARE}/wamr-sources.txt" wamr_listed)
set(wamr_sources "${FIRMWARE}/platform/platform.c" "${FIRMWARE}/../wamr/csrc/floor.c")
foreach(source IN LISTS wamr_listed)
  list(APPEND wamr_sources "${CORE}/${source}")
endforeach()

# The same configuration as firmware/build.sh: fast interpreter with the
# tail-call and bulk-memory floor (docs/adr/0019), no threads, no libc layer.
add_library(wamr STATIC ${wamr_sources})
target_compile_definitions(wamr PUBLIC
  BUILD_TARGET_THUMB "BUILD_TARGET=\"THUMB\""
  BH_MALLOC=wasm_runtime_malloc BH_FREE=wasm_runtime_free
  WASM_ENABLE_INTERP=1 WASM_ENABLE_FAST_INTERP=1 WASM_ENABLE_MINI_LOADER=0
  WASM_ENABLE_AOT=0 WASM_ENABLE_JIT=0 WASM_ENABLE_FAST_JIT=0
  WASM_ENABLE_TAIL_CALL=1 WASM_ENABLE_BULK_MEMORY=1
  WASM_ENABLE_REF_TYPES=1 WASM_ENABLE_SIMD=0 WASM_ENABLE_SHARED_MEMORY=0
  WASM_ENABLE_MULTI_MODULE=0 WASM_ENABLE_LIBC_BUILTIN=0 WASM_ENABLE_LIBC_WASI=0
  WASM_DISABLE_HW_BOUND_CHECK=1 WASM_DISABLE_STACK_HW_BOUND_CHECK=1)
target_include_directories(wamr PUBLIC
  "${FIRMWARE}/platform"
  "${CORE}" "${CORE}/iwasm/include" "${CORE}/iwasm/common" "${CORE}/iwasm/interpreter"
  "${CORE}/shared/utils" "${CORE}/shared/mem-alloc" "${CORE}/shared/platform/include")
target_compile_options(wamr PRIVATE -Os -ffunction-sections -fdata-sections -w)
target_link_libraries(wamr PUBLIC pico_stdlib)

add_executable(goat_rp2040 main.c)
target_include_directories(goat_rp2040 PRIVATE "${CMAKE_CURRENT_BINARY_DIR}")
target_compile_definitions(goat_rp2040 PRIVATE PICO_STACK_SIZE=0x1000)
target_link_libraries(goat_rp2040 wamr pico_stdlib hardware_gpio)
target_link_options(goat_rp2040 PRIVATE -Wl,--gc-sections)
pico_enable_stdio_usb(goat_rp2040 1)
pico_enable_stdio_uart(goat_rp2040 0)
pico_add_extra_outputs(goat_rp2040)

# The interpreter ADR 0019 chose, built from the copy the host driver tests
# (wamr/vendor) with the platform layer firmware/build.sh uses. The source list
# mirrors SOURCES in wamr/build.rs and firmware/build.sh.
get_filename_component(goat_root "${CMAKE_CURRENT_LIST_DIR}/../../../.." ABSOLUTE)
set(core "${goat_root}/wamr/vendor/wasm-micro-runtime/core")

set(sources
  iwasm/common/wasm_application.c
  iwasm/common/wasm_blocking_op.c
  iwasm/common/wasm_c_api.c
  iwasm/common/wasm_exec_env.c
  iwasm/common/wasm_loader_common.c
  iwasm/common/wasm_memory.c
  iwasm/common/wasm_native.c
  iwasm/common/wasm_runtime_common.c
  iwasm/common/wasm_shared_memory.c
  iwasm/common/arch/invokeNative_general.c
  iwasm/interpreter/wasm_loader.c
  iwasm/interpreter/wasm_runtime.c
  iwasm/interpreter/wasm_interp_fast.c
  shared/mem-alloc/ems/ems_alloc.c
  shared/mem-alloc/ems/ems_gc.c
  shared/mem-alloc/ems/ems_hmu.c
  shared/mem-alloc/ems/ems_kfc.c
  shared/mem-alloc/mem_alloc.c
  shared/utils/bh_assert.c
  shared/utils/bh_bitmap.c
  shared/utils/bh_common.c
  shared/utils/bh_hashmap.c
  shared/utils/bh_leb128.c
  shared/utils/bh_list.c
  shared/utils/bh_log.c
  shared/utils/bh_queue.c
  shared/utils/bh_vector.c
  shared/utils/runtime_timer.c)
list(TRANSFORM sources PREPEND "${core}/")

idf_component_register(
  SRCS ${sources}
       "${goat_root}/firmware/platform/platform.c"
       "${goat_root}/wamr/csrc/floor.c"
  INCLUDE_DIRS
       "${core}/iwasm/include"
  PRIV_INCLUDE_DIRS
       "${goat_root}/firmware/platform"
       "${core}" "${core}/iwasm/common" "${core}/iwasm/interpreter"
       "${core}/shared/utils" "${core}/shared/mem-alloc"
       "${core}/shared/platform/include")

target_compile_definitions(${COMPONENT_LIB} PUBLIC
  BUILD_TARGET_RISCV32_ILP32 "BUILD_TARGET=\"RISCV32_ILP32\"")
target_compile_definitions(${COMPONENT_LIB} PRIVATE
  BH_MALLOC=wasm_runtime_malloc BH_FREE=wasm_runtime_free
  WASM_ENABLE_INTERP=1 WASM_ENABLE_FAST_INTERP=1 WASM_ENABLE_MINI_LOADER=0
  WASM_ENABLE_AOT=0 WASM_ENABLE_JIT=0 WASM_ENABLE_FAST_JIT=0
  WASM_ENABLE_TAIL_CALL=1 WASM_ENABLE_BULK_MEMORY=1
  WASM_ENABLE_REF_TYPES=1 WASM_ENABLE_SIMD=0 WASM_ENABLE_SHARED_MEMORY=0
  WASM_ENABLE_MULTI_MODULE=0 WASM_ENABLE_LIBC_BUILTIN=0 WASM_ENABLE_LIBC_WASI=0
  WASM_DISABLE_HW_BOUND_CHECK=1 WASM_DISABLE_STACK_HW_BOUND_CHECK=1)
target_compile_options(${COMPONENT_LIB} PRIVATE -w)

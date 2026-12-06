/* RuntimeInitArgs is a large C struct with a union, so firmware initialises the
   runtime here rather than mirror its layout in Rust. Everything else in the
   WAMR API that firmware calls takes plain pointers and integers. */
#include "wasm_export.h"

bool
goat_runtime_init(void *pool, uint32_t pool_bytes)
{
    RuntimeInitArgs args = { 0 };
    args.mem_alloc_type = Alloc_With_Pool;
    args.mem_alloc_option.pool.heap_buf = pool;
    args.mem_alloc_option.pool.heap_size = pool_bytes;
    return wasm_runtime_full_init(&args);
}

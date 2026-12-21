/* The slice of WAMR's platform API that the interpreter needs on a bare-metal,
   single-threaded board: heap from the C library, no mappings of its own. */
#include "platform_api_vmcore.h"

int
bh_platform_init(void)
{
    return 0;
}

void
bh_platform_destroy(void)
{
}

void *
os_malloc(unsigned size)
{
    return malloc(size);
}

void *
os_realloc(void *ptr, unsigned size)
{
    return realloc(ptr, size);
}

void
os_free(void *ptr)
{
    free(ptr);
}

int
os_vprintf(const char *format, va_list ap)
{
    return vprintf(format, ap);
}

int
os_printf(const char *format, ...)
{
    va_list ap;
    va_start(ap, format);
    int ret = os_vprintf(format, ap);
    va_end(ap);
    return ret;
}

uint64
os_time_get_boot_us(void)
{
    return 0;
}

uint64
os_time_thread_cputime_us(void)
{
    return 0;
}

korp_tid
os_self_thread(void)
{
    return 0;
}

uint8 *
os_thread_get_stack_boundary(void)
{
    return NULL;
}

void
os_thread_jit_write_protect_np(bool enabled)
{
    (void)enabled;
}

/* A lock is a critical section, held from lock to unlock: WAMR takes one only
   around an atomic access to a shared memory, so it is short, and it excludes
   interrupt handlers and, on the RP2040, the other core. The firmware's
   critical-section implementation (goat_board's lock.rs) supplies it. */
extern void goat_critical_enter(uint32_t *restore);
extern void goat_critical_exit(const uint32_t *restore);

int
os_mutex_init(korp_mutex *mutex)
{
    mutex->restore = 0;
    return 0;
}

int
os_mutex_destroy(korp_mutex *mutex)
{
    (void)mutex;
    return 0;
}

int
os_mutex_lock(korp_mutex *mutex)
{
    goat_critical_enter(&mutex->restore);
    return 0;
}

int
os_mutex_unlock(korp_mutex *mutex)
{
    goat_critical_exit(&mutex->restore);
    return 0;
}

/* Condition variables serve only atomic.wait and atomic.notify, which need a
   second thread to wake the waiter. A board runs one, so creating a wait node
   fails and a wait traps with "failed to init wait cond" rather than hanging;
   a notify finds no waiters and never touches the condition. */
int
os_cond_init(korp_cond *cond)
{
    (void)cond;
    return -1;
}

int
os_cond_destroy(korp_cond *cond)
{
    (void)cond;
    return 0;
}

int
os_cond_wait(korp_cond *cond, korp_mutex *mutex)
{
    (void)cond;
    (void)mutex;
    return -1;
}

int
os_cond_reltimedwait(korp_cond *cond, korp_mutex *mutex, uint64 useconds)
{
    (void)cond;
    (void)mutex;
    (void)useconds;
    return -1;
}

int
os_cond_signal(korp_cond *cond)
{
    (void)cond;
    return 0;
}

int
os_cond_broadcast(korp_cond *cond)
{
    (void)cond;
    return 0;
}

/* The module's linear memory comes from WAMR's own heap, not the C library's,
   so the pool is the whole memory budget and no board needs a C heap (_sbrk). */
extern void *wasm_runtime_malloc(unsigned int size);
extern void wasm_runtime_free(void *ptr);

void *
os_mmap(void *hint, size_t size, int prot, int flags, os_file_handle file)
{
    (void)hint;
    (void)prot;
    (void)flags;
    (void)file;
    void *memory = wasm_runtime_malloc((unsigned int)size);
    if (memory)
        memset(memory, 0, size);
    return memory;
}

void
os_munmap(void *addr, size_t size)
{
    (void)size;
    wasm_runtime_free(addr);
}

int
os_mprotect(void *addr, size_t size, int prot)
{
    (void)addr;
    (void)size;
    (void)prot;
    return 0;
}

void *
os_mremap(void *old_addr, size_t old_size, size_t new_size)
{
    return os_mremap_slow(old_addr, old_size, new_size);
}

void
os_dcache_flush(void)
{
}

void
os_icache_flush(void *start, size_t len)
{
    (void)start;
    (void)len;
}

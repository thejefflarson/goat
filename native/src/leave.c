#include <setjmp.h>

static _Thread_local jmp_buf *current;

int goat_task_guard(void (*body)(void *), void *arg) {
    jmp_buf here;
    int left = 1;
    current = &here;
    if (_setjmp(here) == 0) {
        body(arg);
        left = 0;
    }
    current = 0;
    return left;
}

_Noreturn void goat_task_leave(void) { _longjmp(*current, 1); }

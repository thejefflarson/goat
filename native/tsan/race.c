// Two threads bump one counter. Unsynchronized it is a data race ThreadSanitizer must report;
// built with -DFIXED the counter is atomic and the program must run clean.
// .github/scripts/tsan-test.sh builds both to prove the tsan job can fail and can pass.
#include <pthread.h>
#include <stdio.h>

#ifdef FIXED
#include <stdatomic.h>
static atomic_int counter;
#define BUMP() atomic_fetch_add(&counter, 1)
#define READ() atomic_load(&counter)
#else
static int counter;
#define BUMP() (counter += 1)
#define READ() counter
#endif

static void *bump(void *arg) {
  (void)arg;
  for (int i = 0; i < 1000; i++) BUMP();
  return NULL;
}

int main(void) {
  pthread_t a, b;
  pthread_create(&a, NULL, bump, NULL);
  pthread_create(&b, NULL, bump, NULL);
  pthread_join(a, NULL);
  pthread_join(b, NULL);
  printf("%d\n", READ());
  return 0;
}

/* Refuses the starts whose bit is set in REFUSE (first start = bit 0) and counts all others on stderr. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
static unsigned n, real_n;
static void __attribute__((destructor)) report(void) { fprintf(stderr, "starts=%u refused=%u\n", real_n, n - real_n); }
int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *x) {
  static int (*real)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
  if (!real) real = dlsym(RTLD_NEXT, "pthread_create");
  const char *m = getenv("REFUSE");
  unsigned long mask = m ? strtoul(m, 0, 0) : 0;
  if (a) return real(t, a, f, x); /* the Lean runtime starts its own threads with attributes */
  if (mask >> n++ & 1) return EAGAIN;
  real_n++;
  return real(t, a, f, x);
}

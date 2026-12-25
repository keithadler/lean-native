/* Runs the proved bytes of add_const on every length 0..80 at every byte offset 0..63 (or fewer
   with arguments: LENGTHS OFFSETS), natively or on the model under x86-run. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern void add_const(uint8_t *, uint64_t, uint32_t);
__asm__(".text\n.globl add_const\nadd_const:\n.incbin \"addc.bin\"\n");
int main(int c, char **v) {
  int lengths = c > 1 ? atoi(v[1]) : 81, step = c > 2 ? atoi(v[2]) : 1, bad = 0, runs = 0;
  static _Alignas(4096) uint8_t a[4096 + 512], b[sizeof a];
  for (int n = 0; n < lengths; n++) for (int o = 0; o < 64; o += step) {
    uint64_t x = n * 64 + o + 1;
    for (unsigned i = 0; i < sizeof a; i++) a[i] = b[i] = (x = x * 6364136223846793005u + 1442695040888963407u) >> 56;
    uint32_t k = x >> 13;
    uint8_t *p = a + 4096 - 128 + o; /* longer arrays cross into the next page */
    add_const(p, n, k);
    uint8_t *q = b + (p - a);
    for (int i = 0; i < n; i++) { uint32_t w; memcpy(&w, q + 4 * i, 4); w += k; memcpy(q + 4 * i, &w, 4); }
    bad += memcmp(a, b, sizeof a) != 0; runs++;
  }
  printf("%d runs, %d wrong\n", runs, bad); return bad != 0;
}

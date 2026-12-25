/* Runs the proved bytes of compact16 at every pair of input and output offsets 0..63 (or every
   STEPth, first argument) and with overlap, natively or on the model under x86-run. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern uint64_t compact16(const uint8_t *, uint32_t, uint8_t *);
__asm__(".text\n.globl compact16\ncompact16:\n.incbin \"compact.bin\"\n");
int main(int c, char **v) {
  int step = c > 1 ? atoi(v[1]) : 1, bad = 0, runs = 0, counts[17] = {0};
  static _Alignas(4096) uint8_t a[8192], b[sizeof a];
  uint64_t x = 1;
  for (int far = 0; far < 2; far++) /* far = 0: input and output overlap */
  for (int i = 0; i < 64; i += step) for (int o = 0; o < 64; o += step) {
    for (unsigned k = 0; k < sizeof a; k++) a[k] = b[k] = (x = x * 6364136223846793005u + 1442695040888963407u) >> 56;
    int in = 4096 - 32 + i, out = far ? 1024 + o : 4096 - 32 + o; /* some cross into the next page */
    uint32_t w[16], r[16] = {0}, n = 0, bound = x >> 32;
    if (runs % 9 == 0) bound = runs % 2 ? 0 : ~0u;
    memcpy(w, a + in, 64);
    if (runs % 5 == 0) bound = w[3]; /* an equal word is not kept */
    for (int k = 0; k < 16; k++) if (w[k] < bound) r[n++] = w[k];
    memcpy(b + out, r, 64);
    uint64_t got = compact16(a + in, bound, a + out);
    bad += got != n || memcmp(a, b, sizeof a) != 0; runs++; counts[n]++;
  }
  printf("%d runs, %d wrong; runs per count:", runs, bad);
  for (int k = 0; k < 17; k++) printf(" %d", counts[k]);
  puts(""); return bad != 0;
}

/* Runs the two specimens on test data: natively, or on the model under x86-run. */
#include <stdint.h>
#include <stdio.h>
extern uint64_t sum(const uint64_t *, uint64_t), crc(const uint64_t *, uint64_t);
__asm__(".text\n.globl sum\nsum:\n.incbin \"sum.bin\"\n.globl crc\ncrc:\n.incbin \"crc32c.bin\"\n");
static uint64_t ref_crc(const uint8_t *p, uint64_t n) {
  uint32_t c = ~0u;
  while (n--) { c ^= *p++; for (int i = 0; i < 8; i++) c = c & 1 ? (c >> 1) ^ 0x82F63B78 : c >> 1; }
  return (uint32_t)~c;
}
int main(void) {
  static uint64_t a[64]; uint64_t x = 1; int bad = 0;
  for (int i = 0; i < 64; i++) a[i] = x = x * 6364136223846793005u + 1442695040888963407u;
  for (uint64_t n = 0; n <= 64; n++) {
    uint64_t s = 0; for (uint64_t i = 0; i < n; i++) s += a[i];
    bad += sum(a, n) != s; bad += crc(a, n) != ref_crc((uint8_t *)a, 8 * n);
  }
  printf("lengths 0..64, %d wrong\n", bad); return bad != 0;
}

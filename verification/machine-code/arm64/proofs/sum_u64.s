// uint64_t sum(const uint64_t *x0, uint64_t x1) : wrapping sum. Feasibility specimen, not a product kernel.
.text
  mov x2, x0
  mov x0, #0
  cbz x1, 2f
1: ldr x3, [x2], #8
  add x0, x0, x3
  subs x1, x1, #1
  b.ne 1b
2: ret

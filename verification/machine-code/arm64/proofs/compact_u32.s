// uint64_t filter_gt(uint32_t *x0 dst, const uint32_t *x1 src, uint64_t x2 n, uint32_t w3 t)
// keeps the elements > t (unsigned). Feasibility specimen, not a product kernel.
.text
  mov x4, #0
  mov x5, #0
  mov z3.s, w3
  whilelo p0.s, x4, x2
  b.none 2f
1: ld1w {z0.s}, p0/z, [x1, x4, lsl #2]
  cmphi p1.s, p0/z, z0.s, z3.s
  compact z1.s, p1, z0.s
  st1w {z1.s}, p0, [x0, x5, lsl #2]
  incp x5, p1.s
  incw x4
  whilelo p0.s, x4, x2
  b.any 1b
2: mov x0, x5
  ret

// LeanNative.Rewrite.smallDivisors: the divisors d of n with d * d <= n, ascending, tested in SIMD on all threads.
// For n < 2^53 the double quotient n/d is an integer exactly when d divides n: a non-integer n/d is at
// least 1/d away from every integer, and rounding moves it by at most n/d * 2^-53 < 1/d.
#pragma once
#include "ln_kernel.h"
#define LN_DIV_BLOCK 16384
typedef double f64x2 __attribute__((vector_size(16)));
struct ln_div_list { u32 *more; u32 count, cap; u32 d[56]; };  // the first 56 inline, the rest in `more`
struct ln_div { u64 n, root; struct ln_div_list *found; };
static void ln_div_test(struct ln_div_list *l, u64 n, u64 d) {
    if (n % d) return;
    u32 i = l->count++;
    if (i < 56) { l->d[i] = (u32)d; return; }
    i -= 56;
    if (i == l->cap) { l->cap = l->cap ? 2 * l->cap : 64; l->more = realloc(l->more, 4 * (size_t)l->cap); if (!l->more) lean_internal_panic_out_of_memory(); }
    l->more[i] = (u32)d;
}
static void ln_div_task(void *p, u64 t) {
    struct ln_div *c = p; struct ln_div_list *l = &c->found[t]; l->more = 0; l->count = l->cap = 0;
    u64 n = c->n, d = t * LN_DIV_BLOCK + 1, end = d + LN_DIV_BLOCK < c->root + 1 ? d + LN_DIV_BLOCK : c->root + 1;
    if (n >> 53) for (; d < end; d++) ln_div_test(l, n, d);
    const f64x2 x = {(double)n, (double)n};
    for (; d < end; d += 16) {
        f64x2 e = {(double)d, (double)(d + 1)}; i64 hit = 0; i64 __attribute__((vector_size(16))) h = {0};
        for (int i = 0; i < 8; i++) { f64x2 q = x / e; h |= __builtin_elementwise_trunc(q) == q; e += 2; }
        hit = h[0] | h[1];
        if (hit) for (u64 k = d; k < d + 16 && k < end; k++) ln_div_test(l, n, k);
    }
}
static lean_object *ln_small_divisors(u64 n) {
    u64 r = (u64)__builtin_sqrt((double)n);
    while (r && r > n / r) r--;
    while (r + 1 <= n / (r + 1)) r++;
    u64 tasks = (r + LN_DIV_BLOCK - 1) / LN_DIV_BLOCK, count = 0;
    struct ln_div_list one; struct ln_div c = {n, r, tasks > 1 ? malloc(tasks * sizeof one) : &one};
    if (!c.found) lean_internal_panic_out_of_memory();
    ln_for(tasks, ln_div_task, &c);
    for (u64 t = 0; t < tasks; t++) count += c.found[t].count;
    lean_object *out = lean_alloc_array(count, count); u64 k = 0;
    for (u64 t = 0; t < tasks; t++) {
        struct ln_div_list *l = &c.found[t];
        for (u32 i = 0; i < l->count; i++) lean_array_cptr(out)[k++] = lean_box(i < 56 ? l->d[i] : l->more[i - 56]);
        free(l->more);
    }
    if (tasks > 1) free(c.found);
    return out;
}
#define LN_SMALL_DIVISORS(NAME) LEAN_EXPORT lean_object *NAME(u64 n) { return ln_small_divisors(n); }

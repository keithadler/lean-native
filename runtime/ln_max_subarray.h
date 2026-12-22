// LeanNative.Rewrite.MaxSubarray.best: segments are summarized independently (MaxSubarray.seg)
// in SIMD lanes and threads, then combined in order (MaxSubarray.cat, MaxSubarray.join).
// Elements are boxed small integers; ELEM is their C type, sign- or zero-extended to 64 bits.
#pragma once
#include "ln_kernel.h"
typedef struct { i64 sum, pre, suf, best; } ln_seg;
static inline i64 ln_max(i64 a, i64 b) { return a > b ? a : b; }
static inline ln_seg ln_cat(ln_seg a, ln_seg b) {
    return (ln_seg){a.sum + b.sum, ln_max(a.pre, a.sum + b.pre), ln_max(b.suf, a.suf + b.sum), ln_max(ln_max(a.best, b.best), a.suf + b.pre)};
}
typedef i32 i32x4 __attribute__((vector_size(16)));
typedef u64 u64x4 __attribute__((vector_size(32)));
typedef u64x4 __attribute__((aligned(8), may_alias)) u64x4_u;
static inline i32x4 ln_vmax(i32x4 a, i32x4 b) { return __builtin_elementwise_max(a, b); }

typedef i32x4 __attribute__((aligned(4), may_alias)) i32x4_u;
#define LN_BIAS (1u << 19)
static inline bool ln_in_range(u32x4 r) { return (r[0] | r[1] | r[2] | r[3]) >> 20 == 0; }
#define LN_SEG 512  // longest segment: 16 of them fill half of a 64 KiB L1 cache

// 16 consecutive segments of m <= LN_SEG elements, m a multiple of 4, one per 32-bit lane, |x| <= 2^19:
// every sum is below 2^31. The value before the first element, INT32_MIN, never survives it.
// `next` is the memory to read after this block: fetching it meanwhile keeps the memory bus busy.
// `load` reads four elements at an index; `range` collects them for the check on |x|.
static inline i32x4 ln_load_i32(const void *p, u64 i) { return *(const i32x4_u *)((const i32 *)p + i); }
static inline __attribute__((always_inline)) ln_seg ln_seg_lanes(const void *p, u64 m, i32x4 (*load)(const void *, u64), const char *next, u32x4 *range) {
    const i32x4 z = {0}, lo = z + INT32_MIN;
    i32x4 su[4] = {z, z, z, z}, pr[4] = {lo, lo, lo, lo}, sf[4] = {z, z, z, z}, be[4] = {lo, lo, lo, lo};
    for (u64 i = 0; i < m; i += 4)
        for (int g = 0; g < 4; g++) {
            const u64 q = 4 * g * m + i;
            if (next) { __builtin_prefetch(next, 0, 2); __builtin_prefetch(next + 64, 0, 2); next += 128; }
            i32x4 a = load(p, q), b = load(p, q + m), c = load(p, q + 2 * m), d = load(p, q + 3 * m);
            if (range) *range |= ((u32x4)a + LN_BIAS) | ((u32x4)b + LN_BIAS) | ((u32x4)c + LN_BIAS) | ((u32x4)d + LN_BIAS);
            i32x4 ab0 = __builtin_shufflevector(a, b, 0, 4, 2, 6), ab1 = __builtin_shufflevector(a, b, 1, 5, 3, 7);
            i32x4 cd0 = __builtin_shufflevector(c, d, 0, 4, 2, 6), cd1 = __builtin_shufflevector(c, d, 1, 5, 3, 7);
            i32x4 v[4] = {__builtin_shufflevector(ab0, cd0, 0, 1, 4, 5), __builtin_shufflevector(ab1, cd1, 0, 1, 4, 5),
                          __builtin_shufflevector(ab0, cd0, 2, 3, 6, 7), __builtin_shufflevector(ab1, cd1, 2, 3, 6, 7)};
            for (int t = 0; t < 4; t++) {
                su[g] += v[t]; pr[g] = ln_vmax(pr[g], su[g]);
                sf[g] += v[t]; be[g] = ln_vmax(be[g], sf[g]); sf[g] = ln_vmax(z, sf[g]);
            }
        }
    ln_seg s = {su[0][0], pr[0][0], sf[0][0], be[0][0]};
    for (int l = 1; l < 16; l++) s = ln_cat(s, (ln_seg){su[l / 4][l % 4], pr[l / 4][l % 4], sf[l / 4][l % 4], be[l / 4][l % 4]});
    return s;
}

#define LN_MAX_SUBARRAY(NAME, ELEM)                                                                                         \
static inline i32x4 NAME##_load(const void *p, u64 i) {                                                                     \
    const int s = 32 - 8 * (int)sizeof(ELEM);                                                                               \
    return ((i32x4)__builtin_convertvector(*(const u64x4_u *)((lean_object *const *)p + i) >> 1, u32x4) << s) >> s;         \
}                                                                                                                           \
/* 16 * m elements; false if some |x| > 2^19. Data from memory is unboxed first, in order, for the hardware prefetcher. */  \
static bool NAME##_block(lean_object *const *p, u64 m, bool far, ln_seg *out) {                                             \
    u32x4 range = {0};                                                                                                      \
    if (!far) { *out = ln_seg_lanes(p, m, NAME##_load, 0, &range); return ln_in_range(range); }                             \
    i32 buf[16 * LN_SEG] __attribute__((aligned(64)));                                                                      \
    for (u64 i = 0; i < 16 * m; i += 4) { i32x4 v = NAME##_load(p, i); range |= (u32x4)v + LN_BIAS; *(i32x4_u *)(buf + i) = v; }\
    if (!ln_in_range(range)) return false;                                                                                  \
    *out = ln_seg_lanes(buf, m, ln_load_i32, (const char *)(p + 16 * m), 0);                                                \
    return true;                                                                                                            \
}                                                                                                                           \
static ln_seg NAME##_range(lean_object *const *p, u64 n) {                                                                  \
    ln_seg s = {0, INT64_MIN / 2, 0, INT64_MIN / 2};                                                                        \
    const bool far = n > 65536; ln_seg t;                                                                                   \
    while (n) {                                                                                                             \
        u64 m = n / 64 * 4, k = 16 * m; if (m > LN_SEG) m = LN_SEG, k = 16 * m;                                           \
        if (m && NAME##_block(p, m, far, &t)) s = ln_cat(s, t);                                                          \
        else {                                                                                                              \
            if (!m) k = n;                                                                                                  \
            for (u64 i = 0; i < k; i++) {                                                                                   \
                i64 x = (ELEM)((size_t)p[i] >> 1);                                                                          \
                s.sum += x; s.pre = ln_max(s.pre, s.sum); s.suf += x; s.best = ln_max(s.best, s.suf); s.suf = ln_max(0, s.suf); \
            }                                                                                                               \
        }                                                                                                                   \
        p += k; n -= k;                                                                                                     \
    }                                                                                                                       \
    return s;                                                                                                               \
}                                                                                                                           \
struct NAME##_ctx { lean_object *const *p; u64 n, tasks; ln_seg part[256]; };                                               \
static void NAME##_task(void *c_, u64 t) {                                                                                  \
    struct NAME##_ctx *c = c_; u64 lo = c->n * t / c->tasks, hi = c->n * (t + 1) / c->tasks;                                \
    c->part[t] = NAME##_range(c->p + lo, hi - lo);                                                                          \
}                                                                                                                           \
LEAN_EXPORT u64 NAME(b_lean_obj_arg a, u64 init) {                                                                            \
    u64 n = lean_array_size(a), tasks = n >> 16;                                                                            \
    i64 best = (i64)init;                                                                                                   \
    if (n) {                                                                                                                \
        struct NAME##_ctx c; c.p = lean_array_cptr(a); c.n = n; c.tasks = tasks < 1 ? 1 : tasks > 256 ? 256 : tasks;        \
        ln_for(c.tasks, NAME##_task, &c);                                                                                   \
        ln_seg s = c.part[0];                                                                                               \
        for (u64 t = 1; t < c.tasks; t++) s = ln_cat(s, c.part[t]);                                                         \
        best = ln_max(best, s.best);                                                                                        \
    }                                                                                                                       \
    return (u64)best;                                                                                                       \
}

// LeanNative.Rewrite.Contract.contract. The caller has checked Shape.fits: indices are in bounds and
// sizes are below 2^31. Sums are cut into blocks of k (Contract.entry_split); entries are independent.
#pragma once
#include "ln_gpu.h"
#define LN_MR 6
#define LN_NR 16
#define LN_KC 256
#define LN_MC 48
typedef u32x4 __attribute__((aligned(4), may_alias)) u32x4_w;
struct ln_con { lean_object *const *a, *const *b; lean_object **out; u32 *c, *pb; u64 I, J, K, ra, ca, rb, cb, k0, kn; };
static inline u64 ln_min(u64 a, u64 b) { return a < b ? a : b; }
static inline u32 ln_u32(const lean_object *o) { return (u32)((size_t)o >> 1); }
static void ln_con_kern(u64 kc, const u32 *a, const u32 *b, u32 *c, u64 ldc, u64 mr, u64 nr) {
    u32x4 r[LN_MR][4] = {0};
    for (u64 k = 0; k < kc; k++, a += LN_MR, b += LN_NR) {
#pragma clang loop unroll(full)
        for (int i = 0; i < LN_MR; i++)
#pragma clang loop unroll(full)
            for (int j = 0; j < 4; j++) r[i][j] += ((const u32x4_w *)b)[j] * a[i];
    }
    if (mr == LN_MR && nr == LN_NR) { for (int i = 0; i < LN_MR; i++) for (int j = 0; j < 4; j++) *(u32x4_w *)(c + i * ldc + 4 * j) += r[i][j]; return; }
    for (u64 i = 0; i < mr; i++) for (u64 j = 0; j < nr; j++) c[i * ldc + j] += r[i][j / 4][j % 4];
}
static void ln_con_packb(void *p_, u64 p) {
    const struct ln_con *s = p_; u64 j = p * LN_NR, w = ln_min(LN_NR, s->J - j); u32 *d = s->pb + p * LN_NR * LN_KC;
    for (u64 k = 0; k < s->kn; k++, d += LN_NR) {
        lean_object *const *q = s->b + (s->k0 + k) * s->rb + j * s->cb;
        if (w == LN_NR && s->cb == 1) for (u64 x = 0; x < LN_NR; x++) d[x] = ln_u32(q[x]);
        else for (u64 x = 0; x < LN_NR; x++) d[x] = x < w ? ln_u32(q[x * s->cb]) : 0;
    }
}
static void ln_con_rows(void *p_, u64 t) {
    const struct ln_con *s = p_; u32 pa[LN_MC * LN_KC]; u64 i0 = t * LN_MC, m = ln_min(LN_MC, s->I - i0), kn = s->kn;
    for (u64 i = 0; i < m; i += LN_MR) for (u64 x = 0; x < LN_MR; x++) {
        u32 *d = pa + i * kn + x;
        if (i + x < m) { lean_object *const *q = s->a + (i0 + i + x) * s->ra + s->k0 * s->ca; for (u64 k = 0; k < kn; k++) d[k * LN_MR] = ln_u32(q[k * s->ca]); }
        else for (u64 k = 0; k < kn; k++) d[k * LN_MR] = 0;
    }
    for (u64 j = 0; j < s->J; j += LN_NR) for (u64 i = 0; i < m; i += LN_MR)
        ln_con_kern(kn, pa + i * kn, s->pb + j * LN_KC, s->c + (i0 + i) * s->J + j, s->J, ln_min(LN_MR, m - i), ln_min(LN_NR, s->J - j));
}
#define LN_BOX_BLOCK 32768
static void ln_con_box(void *p_, u64 t) {
    const struct ln_con *s = p_; u64 lo = t * LN_BOX_BLOCK, hi = ln_min(lo + LN_BOX_BLOCK, s->I * s->J); u64 *o = (u64 *)s->out;
    for (u64 i = lo; i < hi; i++) o[i] = ((u64)s->c[i] << 1) | 1;
}
#ifdef LN_HAVE_CUDA
static void ln_con_touch(void *p_, u64 t) {  // page faults are cheaper on the CPU than on the GPU
    const struct ln_con *s = p_; u64 lo = t * LN_BOX_BLOCK, hi = ln_min(lo + LN_BOX_BLOCK, s->I * s->J);
    for (u64 i = lo; i < hi; i += 512) ((volatile u64 *)s->out)[i] = 1;
}
static bool ln_con_gpu(struct ln_con *s) {
    u64 na = (s->I - 1) * s->ra + (s->K - 1) * s->ca + 1, nb = (s->K - 1) * s->rb + (s->J - 1) * s->cb + 1, nc = s->I * s->J;
    bool ok = false; ln_cuctx old;
    pthread_mutex_lock(&ln_gpu.m);
    if (ln_gpu_open() && !ln_gpu.push(ln_gpu.ctx)) {
        ln_cuptr a = ln_gpu_buf(0, 4 * na), b = ln_gpu_buf(1, 4 * nb), c = ln_gpu_buf(2, 4 * nc);
        if (a && b && c) {
            void *ua[] = {&s->a, &a, &na}, *ub[] = {&s->b, &b, &nb}, *bx[] = {&c, &s->out, &nc};
            void *mu[] = {&a, &b, &c, &s->I, &s->J, &s->K, &s->ra, &s->ca, &s->rb, &s->cb};
            ok = ln_gpu_run("ln_unbox", 256, 1, 256, ua) && ln_gpu_run("ln_unbox", 256, 1, 256, ub)
              && ln_gpu_run("ln_contract", (unsigned)((s->J + 63) / 64), (unsigned)((s->I + 63) / 64), 256, mu);
            if (ok) { ln_for((nc + LN_BOX_BLOCK - 1) / LN_BOX_BLOCK, ln_con_touch, s); ok = ln_gpu_run("ln_box", 256, 1, 256, bx); }
            ok = !ln_gpu.sync() && ok;  // always wait: queued kernels may still read the operands
        }
        ln_gpu.pop(&old);
    }
    pthread_mutex_unlock(&ln_gpu.m);
    return ok;
}
#endif
static lean_object *ln_contract(b_lean_obj_arg a, b_lean_obj_arg b, u64 I, u64 J, u64 K, u64 ra, u64 ca, u64 rb, u64 cb) {
    u64 nc = I * J;
    lean_object *out = lean_alloc_array(nc, nc);
    if (!nc) return out;
    struct ln_con s = {lean_array_cptr(a), lean_array_cptr(b), lean_array_cptr(out), 0, 0, I, J, K, ra, ca, rb, cb, 0, 0};
#ifdef LN_HAVE_CUDA
    bool must = ln_gpu_is("require");
    if (K && ((double)I * J * K >= 1e8 || must)) {
        if (ln_con_gpu(&s)) return out;
        if (must) lean_internal_panic("LEAN_NATIVE_GPU=require: the GPU kernel failed");
    }
#endif
    s.c = calloc(nc, 4); s.pb = malloc((J + LN_NR) * LN_KC * 4);
    if (!s.c || !s.pb) lean_internal_panic_out_of_memory();
    for (s.k0 = 0; s.k0 < K; s.k0 += LN_KC) {
        s.kn = ln_min(LN_KC, K - s.k0);
        ln_for((J + LN_NR - 1) / LN_NR, ln_con_packb, &s);
        ln_for((I + LN_MC - 1) / LN_MC, ln_con_rows, &s);
    }
    ln_for((nc + LN_BOX_BLOCK - 1) / LN_BOX_BLOCK, ln_con_box, &s);
    free(s.c); free(s.pb);
    return out;
}
#define LN_CONTRACT(NAME)                                                                                          \
LEAN_EXPORT lean_object *NAME(lean_object *I, lean_object *J, lean_object *K, lean_object *ra, lean_object *ca,    \
                              lean_object *rb, lean_object *cb, b_lean_obj_arg a, b_lean_obj_arg b) {              \
    return ln_contract(a, b, lean_unbox(I), lean_unbox(J), lean_unbox(K), lean_unbox(ra), lean_unbox(ca), lean_unbox(rb), lean_unbox(cb)); \
}

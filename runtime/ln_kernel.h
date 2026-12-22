// Runtime of the C code printed by LeanNative.Rewrite.Emit: vectors and a thread pool.
#pragma once
#define _GNU_SOURCE
#include <lean/lean.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64; typedef int32_t i32; typedef int64_t i64;
typedef u32 u32x4 __attribute__((vector_size(16)));
typedef u32 u32x16 __attribute__((vector_size(64)));
typedef u32 __attribute__((aligned(1), may_alias)) u32_u;
typedef u32x4 __attribute__((aligned(1), may_alias)) u32x4_u;

// Runs fn(ctx, 0 .. tasks-1), each index exactly once, and returns when all are done.
// Threads: LEAN_NUM_THREADS, else the CPUs this process may use. Idle workers spin briefly, then sleep.
typedef void (*ln_task)(void *ctx, u64 i);
static struct {
    pthread_mutex_t busy, m; pthread_cond_t wake;
    ln_task fn; void *ctx; u64 tasks; int threads, sleeping; cpu_set_t cpus;
    _Atomic u64 next, gen; _Atomic int left;
} ln_pool = {.busy = PTHREAD_MUTEX_INITIALIZER, .m = PTHREAD_MUTEX_INITIALIZER, .wake = PTHREAD_COND_INITIALIZER};
static void ln_drain(void) { u64 i; while ((i = atomic_fetch_add(&ln_pool.next, 1)) < ln_pool.tasks) ln_pool.fn(ln_pool.ctx, i); }
static inline void ln_pause(void) {
#if defined(__aarch64__)
    __asm__ volatile("isb");
#elif defined(__x86_64__)
    __builtin_ia32_pause();
#endif
}
static void *ln_worker(void *arg) {
    int k = (int)(intptr_t)arg;
    for (int c = 0; c < CPU_SETSIZE; c++)
        if (CPU_ISSET(c, &ln_pool.cpus) && k-- == 0) { cpu_set_t s; CPU_ZERO(&s); CPU_SET(c, &s); pthread_setaffinity_np(pthread_self(), sizeof s, &s); break; }
    for (u64 seen = 0;; seen++) {
        for (int i = 0; atomic_load(&ln_pool.gen) == seen && i < 20000; i++) ln_pause();
        if (atomic_load(&ln_pool.gen) == seen) {
            pthread_mutex_lock(&ln_pool.m);
            ln_pool.sleeping++;
            while (atomic_load(&ln_pool.gen) == seen) pthread_cond_wait(&ln_pool.wake, &ln_pool.m);
            ln_pool.sleeping--;
            pthread_mutex_unlock(&ln_pool.m);
        }
        ln_drain();
        atomic_fetch_sub(&ln_pool.left, 1);
    }
    return 0;
}
static int ln_threads(void) {
    if (!ln_pool.threads) {
        sched_getaffinity(0, sizeof ln_pool.cpus, &ln_pool.cpus);
        const char *e = getenv("LEAN_NUM_THREADS"); int n = CPU_COUNT(&ln_pool.cpus), t = e ? atoi(e) : n;
        t = t < 1 ? 1 : t > n ? n : t; int up = 1;
        for (; up < t; up++) { pthread_t h; if (pthread_create(&h, 0, ln_worker, (void *)(intptr_t)up)) break; pthread_detach(h); }
        ln_pool.threads = up;
    }
    return ln_pool.threads;
}
static void ln_for(u64 tasks, ln_task fn, void *ctx) {
    pthread_mutex_lock(&ln_pool.busy);
    if (tasks <= 1 || ln_threads() == 1) { pthread_mutex_unlock(&ln_pool.busy); for (u64 i = 0; i < tasks; i++) fn(ctx, i); return; }
    ln_pool.fn = fn; ln_pool.ctx = ctx; ln_pool.tasks = tasks;
    atomic_store(&ln_pool.next, 0); atomic_store(&ln_pool.left, ln_pool.threads - 1);
    pthread_mutex_lock(&ln_pool.m);
    atomic_fetch_add(&ln_pool.gen, 1);
    if (ln_pool.sleeping) pthread_cond_broadcast(&ln_pool.wake);
    pthread_mutex_unlock(&ln_pool.m);
    ln_drain();
    while (atomic_load(&ln_pool.left)) ln_pause();
    pthread_mutex_unlock(&ln_pool.busy);
}

// out[4*W*l + 4*w ..] = in[same] ^ v[w][l] for 16 lanes l and W words w
static inline void ln_xor_lanes(const u8 *in, u8 *out, const u32x16 *v, int W) {
    int w = 0;
    for (; w + 4 <= W; w += 4)
        for (int g = 0; g < 4; g++) {
            u32x4 a, b, c, d;
            memcpy(&a, (const u32 *)&v[w] + 4 * g, 16); memcpy(&b, (const u32 *)&v[w + 1] + 4 * g, 16);
            memcpy(&c, (const u32 *)&v[w + 2] + 4 * g, 16); memcpy(&d, (const u32 *)&v[w + 3] + 4 * g, 16);
            u32x4 ab0 = __builtin_shufflevector(a, b, 0, 4, 2, 6), ab1 = __builtin_shufflevector(a, b, 1, 5, 3, 7);
            u32x4 cd0 = __builtin_shufflevector(c, d, 0, 4, 2, 6), cd1 = __builtin_shufflevector(c, d, 1, 5, 3, 7);
            u32x4 r[4] = {__builtin_shufflevector(ab0, cd0, 0, 1, 4, 5), __builtin_shufflevector(ab1, cd1, 0, 1, 4, 5),
                          __builtin_shufflevector(ab0, cd0, 2, 3, 6, 7), __builtin_shufflevector(ab1, cd1, 2, 3, 6, 7)};
            for (int l = 0; l < 4; l++) { size_t o = 4 * (size_t)W * (4 * g + l) + 4 * w; *(u32x4_u *)(out + o) = *(const u32x4_u *)(in + o) ^ r[l]; }
        }
    for (; w < W; w++) for (int l = 0; l < 16; l++) { size_t o = 4 * ((size_t)W * l + w); *(u32_u *)(out + o) = *(const u32_u *)(in + o) ^ v[w][l]; }
}

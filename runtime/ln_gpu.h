// Runs generated CUDA kernels through the driver library, loaded at run time: programs start and
// work without a GPU. Device code is the fatbin embedded by build-exe when it finds nvcc.
// Kernels read and write Lean's heap directly, which needs a GPU that uses the host page tables.
// Any failure returns false and the CPU code runs instead. LEAN_NATIVE_GPU=off disables the GPU;
// LEAN_NATIVE_GPU=require uses it for every size and stops the program if it fails (for tests).
#pragma once
#include "ln_kernel.h"
#include <dlfcn.h>
#ifdef LN_HAVE_CUDA
extern const unsigned char ln_fatbin[];
typedef struct CUctx_st *ln_cuctx; typedef struct CUmod_st *ln_cumod; typedef struct CUfunc_st *ln_cufn;
typedef unsigned long long ln_cuptr;
static struct {
    pthread_mutex_t m; int state;  // 0 untried, 1 ready, -1 unavailable
    ln_cuctx ctx; ln_cumod mod; ln_cuptr buf[3]; size_t size[3];
    int (*push)(ln_cuctx), (*pop)(ln_cuctx *), (*sync)(void), (*alloc)(ln_cuptr *, size_t), (*release)(ln_cuptr);
    int (*fn)(ln_cufn *, ln_cumod, const char *);
    int (*launch)(ln_cufn, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void *, void **, void **);
} ln_gpu = {.m = PTHREAD_MUTEX_INITIALIZER};
static bool ln_gpu_is(const char *mode) { const char *e = getenv("LEAN_NATIVE_GPU"); return e && !strcmp(e, mode); }
static bool ln_gpu_open(void) {
    if (ln_gpu.state) return ln_gpu.state > 0;
    ln_gpu.state = -1;
    if (ln_gpu_is("off")) return false;
    void *l = dlopen("libcuda.so.1", RTLD_NOW); if (!l) return false;
    int (*init)(unsigned) = dlsym(l, "cuInit"), (*get)(int *, int) = dlsym(l, "cuDeviceGet"), (*attr)(int *, int, int) = dlsym(l, "cuDeviceGetAttribute");
    int (*retain)(ln_cuctx *, int) = dlsym(l, "cuDevicePrimaryCtxRetain"), (*load)(ln_cumod *, const void *) = dlsym(l, "cuModuleLoadData");
    ln_gpu.push = dlsym(l, "cuCtxPushCurrent_v2"); ln_gpu.pop = dlsym(l, "cuCtxPopCurrent_v2"); ln_gpu.sync = dlsym(l, "cuCtxSynchronize");
    ln_gpu.alloc = dlsym(l, "cuMemAlloc_v2"); ln_gpu.release = dlsym(l, "cuMemFree_v2");
    ln_gpu.fn = dlsym(l, "cuModuleGetFunction"); ln_gpu.launch = dlsym(l, "cuLaunchKernel");
    if (!init || !get || !attr || !retain || !load || !ln_gpu.push || !ln_gpu.pop || !ln_gpu.sync || !ln_gpu.alloc || !ln_gpu.release || !ln_gpu.fn || !ln_gpu.launch) return false;
    int d, pageable = 0; ln_cuctx old;
    // 100 = CU_DEVICE_ATTRIBUTE_PAGEABLE_MEMORY_ACCESS_USES_HOST_PAGE_TABLES
    if (init(0) || get(&d, 0) || attr(&pageable, 100, d) || !pageable || retain(&ln_gpu.ctx, d) || ln_gpu.push(ln_gpu.ctx)) return false;
    if (!load(&ln_gpu.mod, ln_fatbin)) ln_gpu.state = 1;
    ln_gpu.pop(&old);
    return ln_gpu.state > 0;
}
// device buffer k of at least n bytes, kept for later calls; 0 on failure
static ln_cuptr ln_gpu_buf(int k, size_t n) {
    if (ln_gpu.size[k] < n) {
        if (ln_gpu.size[k]) ln_gpu.release(ln_gpu.buf[k]);
        ln_gpu.size[k] = 0;
        if (ln_gpu.alloc(&ln_gpu.buf[k], n)) return 0;
        ln_gpu.size[k] = n;
    }
    return ln_gpu.buf[k];
}
static bool ln_gpu_run(const char *name, unsigned gx, unsigned gy, unsigned block, void **args) {
    ln_cufn f; return !ln_gpu.fn(&f, ln_gpu.mod, name) && !ln_gpu.launch(f, gx, gy, 1, block, 1, 1, 0, 0, args, 0);
}
#endif

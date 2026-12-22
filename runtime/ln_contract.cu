// CUDA side of ln_contract.h: out[i, j] = sum over k of a[i * ra + k * ca] * b[k * rb + j * cb], modulo 2^32.
typedef unsigned u32; typedef unsigned long long u64;
// Lean boxes a UInt32 x as the 64-bit word 2x + 1. Each boxed array is read or written once, in order.
extern "C" __global__ void ln_unbox(const u64 *in, u32 *out, u64 n) {
    for (u64 i = (u64)blockIdx.x * blockDim.x + threadIdx.x; i < n; i += (u64)gridDim.x * blockDim.x) out[i] = (u32)(in[i] >> 1);
}
extern "C" __global__ void ln_box(const u32 *in, u64 *out, u64 n) {
    for (u64 i = (u64)blockIdx.x * blockDim.x + threadIdx.x; i < n; i += (u64)gridDim.x * blockDim.x) out[i] = ((u64)in[i] << 1) | 1;
}
// One group computes a T x T tile. Blocks of KS values of k (Contract.entry_split) are staged in shared
// memory; each of the 256 threads keeps a 4 x 4 patch of the tile in registers.
#define T 64
#define KS 32
extern "C" __global__ void ln_contract(const u32 *__restrict__ a, const u32 *__restrict__ b, u32 *__restrict__ c,
                                       u64 I, u64 J, u64 K, u64 ra, u64 ca, u64 rb, u64 cb) {
    __shared__ __align__(16) u32 sa[KS][T]; __shared__ __align__(16) u32 sb[KS][T];
    const int t = threadIdx.x, pr = (t / 16) * 4, pc = (t % 16) * 4;
    const u64 r0 = (u64)blockIdx.y * T, c0 = (u64)blockIdx.x * T;
    u32 acc[4][4] = {};
    for (u64 k0 = 0; k0 < K; k0 += KS) {
        for (int e = t; e < KS * T; e += 256) {
            u64 k = k0 + e / T; int x = e % T;
            sa[e / T][x] = (k < K && r0 + x < I) ? a[(r0 + x) * ra + k * ca] : 0;
            sb[e / T][x] = (k < K && c0 + x < J) ? b[k * rb + (c0 + x) * cb] : 0;
        }
        __syncthreads();
        for (int k = 0; k < KS; k++) {
            uint4 u = *(const uint4 *)&sa[k][pr], v = *(const uint4 *)&sb[k][pc];
            const u32 x[4] = {u.x, u.y, u.z, u.w}, y[4] = {v.x, v.y, v.z, v.w};
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) acc[i][j] += x[i] * y[j];
        }
        __syncthreads();
    }
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++)
        if (r0 + pr + i < I && c0 + pc + j < J) c[(r0 + pr + i) * J + c0 + pc + j] = acc[i][j];
}

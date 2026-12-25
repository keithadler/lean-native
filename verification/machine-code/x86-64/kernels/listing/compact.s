# uint32_t compact16(const uint32_t in[16], uint32_t bound, uint32_t out[16]):
# keep the words below bound, in order; zeros after them. One step of a compaction loop.
	vpbroadcastd %esi, %zmm0
	vmovdqu32 (%rdi), %zmm1
	vpcmpltud %zmm0, %zmm1, %k1
	vpcompressd %zmm1, %zmm2{%k1}{z}
	vmovdqu32 %zmm2, (%rdx)
	kmovw %k1, %eax
	popcntl %eax, %eax
	leaq (%rdx,%rax,4), %rdx
	vzeroupper
	ret

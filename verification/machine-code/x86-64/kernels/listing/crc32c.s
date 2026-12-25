# uint32_t crc32c(const uint64_t *p /*rdi*/, uint64_t n /*rsi*/)   -- feasibility specimen
	movl	$0xffffffff, %eax
	testq	%rsi, %rsi
	je	2f
1:	crc32q	(%rdi), %rax
	addq	$8, %rdi
	decq	%rsi
	jne	1b
2:	notl	%eax
	ret

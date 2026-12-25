# uint64_t sum(const uint64_t *p /*rdi*/, uint64_t n /*rsi*/)   -- feasibility specimen
	xorl	%eax, %eax
	testq	%rsi, %rsi
	je	2f
1:	addq	(%rdi), %rax
	addq	$8, %rdi
	decq	%rsi
	jne	1b
2:	ret

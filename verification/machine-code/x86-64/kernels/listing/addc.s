# add_const(rdi: u32 *array, rsi: count, edx: constant)
	.intel_syntax noprefix
	.globl add_const
add_const:
	vpbroadcastd zmm0, edx
	sub rsi, 16
	jb 2f
1:	vmovdqu32 zmm1, [rdi]
	vpaddd zmm1, zmm1, zmm0
	vmovdqu32 [rdi], zmm1
	add rdi, 64
	sub rsi, 16
	jae 1b
2:	add rsi, 16
	je 4f
3:	mov eax, [rdi]
	add eax, edx
	mov [rdi], eax
	add rdi, 4
	dec rsi
	jne 3b
4:	vzeroupper
	ret
	.section .note.GNU-stack,"",@progbits

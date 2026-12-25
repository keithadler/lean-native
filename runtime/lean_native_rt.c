/* lean_native_rt.c: Closed 1-to-1 C-ABI shim library for LeanNative (synced with RuntimeAbi.lean). */
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <unistd.h>

/* `libleanshared` exports with no `lean.h` prototype (signatures as `EmitC` declares them). */
LEAN_EXPORT lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lean_get_stderr(void);
LEAN_EXPORT lean_object* lean_get_stdout(void);
LEAN_EXPORT lean_object* lean_io_getenv(lean_object*);
LEAN_EXPORT lean_object* lean_io_mono_ms_now(void);
LEAN_EXPORT lean_object* lean_io_mono_nanos_now(void);
LEAN_EXPORT lean_object* lean_io_rename(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_st_ref_ptr_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_string_from_utf8_unchecked(lean_object*);
LEAN_EXPORT lean_object* lean_string_to_utf8(lean_object*);
LEAN_EXPORT uint8_t lean_string_validate_utf8(lean_object*);

#ifdef __cplusplus
extern "C" {
#endif

LEAN_EXPORT lean_obj_res lean_native_rt_box(size_t a0);
LEAN_EXPORT size_t lean_native_rt_unbox(b_lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_is_scalar(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint32(uint32_t a0);
LEAN_EXPORT unsigned lean_native_rt_unbox_uint32(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint64(uint64_t a0);
LEAN_EXPORT uint64_t lean_native_rt_unbox_uint64(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_box_usize(size_t a0);
LEAN_EXPORT size_t lean_native_rt_unbox_usize(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_inc(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_dec(lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_inc_ref(b_lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_dec_ref(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_is_exclusive_obj(b_lean_obj_arg a0);
LEAN_EXPORT unsigned lean_native_rt_obj_tag(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_ctor(unsigned a0, unsigned a1, unsigned a2);
LEAN_EXPORT lean_obj_res lean_native_rt_reuse_or_alloc_ctor(lean_obj_arg a0, unsigned a1, unsigned a2, unsigned a3);
LEAN_EXPORT unsigned lean_native_rt_ctor_num_objs(b_lean_obj_arg a0);
LEAN_EXPORT b_lean_obj_res lean_native_rt_ctor_get(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set(b_lean_obj_arg a0, unsigned a1, lean_obj_arg a2);
LEAN_EXPORT void lean_native_rt_ctor_set_tag(b_lean_obj_arg a0, uint8_t a1);
LEAN_EXPORT uint8_t lean_native_rt_ctor_get_uint8(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint8(b_lean_obj_arg a0, unsigned a1, uint8_t a2);
LEAN_EXPORT uint16_t lean_native_rt_ctor_get_uint16(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint16(b_lean_obj_arg a0, unsigned a1, uint16_t a2);
LEAN_EXPORT uint32_t lean_native_rt_ctor_get_uint32(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint32(b_lean_obj_arg a0, unsigned a1, uint32_t a2);
LEAN_EXPORT uint64_t lean_native_rt_ctor_get_uint64(b_lean_obj_arg a0, unsigned a1);
LEAN_EXPORT void lean_native_rt_ctor_set_uint64(b_lean_obj_arg a0, unsigned a1, uint64_t a2);
LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_le(b_lean_obj_arg a0, b_lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_size(b_lean_obj_arg a0);
LEAN_EXPORT size_t lean_native_rt_array_size(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_array_uget(b_lean_obj_arg a0, size_t a1);
LEAN_EXPORT b_lean_obj_res lean_native_rt_array_uget_borrowed(b_lean_obj_arg a0, size_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_to_list(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_array_with_capacity(b_lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_byte_array(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_push(lean_obj_arg a0, uint8_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_size(lean_obj_arg a0);
LEAN_EXPORT size_t lean_native_rt_sarray_size(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_uget(lean_obj_arg a0, size_t a1);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_get(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_byte_array_fget(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_uset(lean_obj_arg a0, size_t a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_set(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_fset(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_push(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fget(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_get(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fset(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_set(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_uset(lean_obj_arg a0, size_t a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_pop(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_array_fswap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_swap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_mk_array(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_sub(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mul(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_div(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mod(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_lt(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_land(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lor(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lxor(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftl(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftr(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT size_t lean_native_rt_usize_of_nat(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint64_to_nat(uint64_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint32_to_nat(uint32_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_uint8_to_nat(uint8_t a0);
LEAN_EXPORT lean_obj_res lean_native_rt_usize_to_nat(size_t a0);
LEAN_EXPORT uint64_t lean_native_rt_uint64_of_nat(lean_obj_arg a0);
LEAN_EXPORT uint32_t lean_native_rt_uint32_of_nat(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_uint8_of_nat(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_mk_ref(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_get(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_swap(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_take(lean_obj_arg a0);
LEAN_EXPORT void lean_native_rt_ctor_set_usize(lean_obj_arg a0, unsigned a1, size_t a2);
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_closure(void* a0, unsigned a1, unsigned a2);
LEAN_EXPORT void lean_native_rt_closure_set(lean_obj_arg a0, unsigned a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_1(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_2(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_3(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_4(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_5(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_6(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_7(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_8(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_9(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_10(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_11(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_12(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_13(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_14(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_15(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15);
LEAN_EXPORT lean_obj_res lean_native_rt_apply_16(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15, lean_obj_arg a16);

LEAN_EXPORT lean_obj_res lean_native_rt_array_fget_borrowed(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_borrowed(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2);
LEAN_EXPORT lean_obj_res lean_native_rt_array_mk(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_copy_slice(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, uint8_t a5);
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_mk(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_get_stderr(void);
LEAN_EXPORT lean_obj_res lean_native_rt_get_stdout(void);
LEAN_EXPORT uint8_t lean_native_rt_int32_dec_eq(uint32_t a0, uint32_t a1);
LEAN_EXPORT uint32_t lean_native_rt_int32_of_int(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_int32_to_int(uint32_t a0);
LEAN_EXPORT uint64_t lean_native_rt_int64_of_int(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_int_add(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_int_dec_eq(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_int_dec_le(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_int_dec_lt(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_int_dec_nonneg(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_int_div(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_int_ediv(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_int_emod(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_int_mod(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_int_mul(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_int_neg(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_int_sub(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_io_getenv(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_io_mono_ms_now(void);
LEAN_EXPORT lean_obj_res lean_native_rt_io_mono_nanos_now(void);
LEAN_EXPORT lean_obj_res lean_native_rt_io_rename(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_abs(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_gcd(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_log2(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_pow(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_nat_to_int(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_obj_tag_nat(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_sarray_dec_eq(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_st_ref_ptr_eq(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_put(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_append(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_string_dec_eq(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint8_t lean_native_rt_string_dec_lt(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_from_utf8_unchecked(lean_obj_arg a0);
LEAN_EXPORT uint64_t lean_native_rt_string_hash(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_string_length(lean_obj_arg a0);
LEAN_EXPORT uint8_t lean_native_rt_string_memcmp(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4);
LEAN_EXPORT lean_obj_res lean_native_rt_string_mk(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_string_push(lean_obj_arg a0, uint32_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_to_utf8(lean_obj_arg a0);
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_byte_size(lean_obj_arg a0);
LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get_fast(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next_fast(lean_obj_arg a0, lean_obj_arg a1);
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_set(lean_obj_arg a0, lean_obj_arg a1, uint32_t a2);
LEAN_EXPORT uint8_t lean_native_rt_string_validate_utf8(lean_obj_arg a0);
LEAN_EXPORT uint16_t lean_native_rt_uint16_shift_left(uint16_t a0, uint16_t a1);
LEAN_EXPORT uint16_t lean_native_rt_uint16_shift_right(uint16_t a0, uint16_t a1);
LEAN_EXPORT lean_obj_res lean_native_rt_uint16_to_nat(uint16_t a0);
LEAN_EXPORT uint32_t lean_native_rt_uint16_to_uint32(uint16_t a0);
LEAN_EXPORT uint8_t lean_native_rt_uint16_to_uint8(uint16_t a0);
LEAN_EXPORT uint32_t lean_native_rt_uint32_complement(uint32_t a0);
LEAN_EXPORT size_t lean_native_rt_uint32_to_usize(uint32_t a0);
LEAN_EXPORT uint64_t lean_native_rt_uint64_mix_hash(uint64_t a0, uint64_t a1);
LEAN_EXPORT uint8_t lean_native_rt_uint8_shift_left(uint8_t a0, uint8_t a1);
LEAN_EXPORT uint8_t lean_native_rt_uint8_shift_right(uint8_t a0, uint8_t a1);
LEAN_EXPORT uint16_t lean_native_rt_uint8_to_uint16(uint8_t a0);
LEAN_EXPORT uint32_t lean_native_rt_uint8_to_uint32(uint8_t a0);

LEAN_EXPORT lean_obj_res lean_native_rt_box(size_t a0) { return lean_box(a0); }
LEAN_EXPORT size_t lean_native_rt_unbox(b_lean_obj_arg a0) { return lean_unbox(a0); }
LEAN_EXPORT uint8_t lean_native_rt_is_scalar(b_lean_obj_arg a0) { return lean_is_scalar(a0) ? 1 : 0; }
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint32(uint32_t a0) { return lean_box_uint32(a0); }
LEAN_EXPORT unsigned lean_native_rt_unbox_uint32(b_lean_obj_arg a0) { return lean_unbox_uint32(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_box_uint64(uint64_t a0) { return lean_box_uint64(a0); }
LEAN_EXPORT uint64_t lean_native_rt_unbox_uint64(b_lean_obj_arg a0) { return lean_unbox_uint64(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_box_usize(size_t a0) { return lean_box_usize(a0); }
LEAN_EXPORT size_t lean_native_rt_unbox_usize(b_lean_obj_arg a0) { return lean_unbox_usize(a0); }
LEAN_EXPORT void lean_native_rt_inc(b_lean_obj_arg a0) { lean_inc(a0); }
LEAN_EXPORT void lean_native_rt_dec(lean_obj_arg a0) { lean_dec(a0); }
LEAN_EXPORT void lean_native_rt_inc_ref(b_lean_obj_arg a0) { lean_inc_ref(a0); }
LEAN_EXPORT void lean_native_rt_dec_ref(lean_obj_arg a0) { lean_dec_ref(a0); }
LEAN_EXPORT uint8_t lean_native_rt_is_exclusive_obj(b_lean_obj_arg a0) { return (!lean_is_scalar(a0) && lean_is_exclusive(a0)) ? 1 : 0; }
LEAN_EXPORT unsigned lean_native_rt_obj_tag(b_lean_obj_arg a0) { return lean_obj_tag(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_ctor(unsigned a0, unsigned a1, unsigned a2) { return lean_alloc_ctor(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_reuse_or_alloc_ctor(lean_obj_arg slot, unsigned tag, unsigned num_objs, unsigned scalar_sz) {
    if (!lean_is_scalar(slot) && lean_is_exclusive(slot) && lean_ptr_tag(slot) <= LeanMaxCtorTag &&
        lean_ctor_num_objs(slot) == num_objs && tag <= LeanMaxCtorTag) {
        size_t needed = lean_usize_add_checked(
            lean_usize_add_checked(sizeof(lean_ctor_object), lean_usize_mul_checked(sizeof(void *), num_objs)),
            scalar_sz);
#ifdef LEAN_MIMALLOC
        size_t target_cap = lean_align(needed, LEAN_OBJECT_SIZE_DELTA);
#else
        size_t target_cap = needed;
#endif
        if (lean_object_byte_size(slot) == target_cap) {
            for (unsigned i = 0; i < num_objs; i++) {
                lean_ctor_release(slot, i);
            }
            for (size_t off = needed; off < target_cap; off++) {
                ((unsigned char *)slot)[off] = 0;
            }
            lean_ctor_set_tag(slot, (uint8_t)tag);
            return slot;
        }
    }
    lean_dec(slot);
    return lean_alloc_ctor(tag, num_objs, scalar_sz);
}
LEAN_EXPORT unsigned lean_native_rt_ctor_num_objs(b_lean_obj_arg a0) { return lean_ctor_num_objs(a0); }
LEAN_EXPORT b_lean_obj_res lean_native_rt_ctor_get(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set(b_lean_obj_arg a0, unsigned a1, lean_obj_arg a2) { lean_ctor_set(a0, a1, a2); }
LEAN_EXPORT void lean_native_rt_ctor_set_tag(b_lean_obj_arg a0, uint8_t a1) { lean_ctor_set_tag(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_ctor_get_uint8(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint8(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint8(b_lean_obj_arg a0, unsigned a1, uint8_t a2) { lean_ctor_set_uint8(a0, a1, a2); }
LEAN_EXPORT uint16_t lean_native_rt_ctor_get_uint16(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint16(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint16(b_lean_obj_arg a0, unsigned a1, uint16_t a2) { lean_ctor_set_uint16(a0, a1, a2); }
LEAN_EXPORT uint32_t lean_native_rt_ctor_get_uint32(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint32(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint32(b_lean_obj_arg a0, unsigned a1, uint32_t a2) { lean_ctor_set_uint32(a0, a1, a2); }
LEAN_EXPORT uint64_t lean_native_rt_ctor_get_uint64(b_lean_obj_arg a0, unsigned a1) { return lean_ctor_get_uint64(a0, a1); }
LEAN_EXPORT void lean_native_rt_ctor_set_uint64(b_lean_obj_arg a0, unsigned a1, uint64_t a2) { lean_ctor_set_uint64(a0, a1, a2); }
LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return (lean_ptr_addr(a0) == lean_ptr_addr(a1)) ? 1 : 0; }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_add(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_eq(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_le(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_le(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_size(b_lean_obj_arg a0) { return lean_array_get_size(a0); }
LEAN_EXPORT size_t lean_native_rt_array_size(b_lean_obj_arg a0) { return lean_array_size(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_uget(b_lean_obj_arg a0, size_t a1) { return lean_array_uget(a0, a1); }
LEAN_EXPORT b_lean_obj_res lean_native_rt_array_uget_borrowed(b_lean_obj_arg a0, size_t a1) { return lean_array_uget_borrowed(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_to_list(lean_obj_arg a0) { return lean_array_to_list(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_array_with_capacity(b_lean_obj_arg a0) { return lean_mk_empty_array_with_capacity(a0); }

LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_byte_array(lean_obj_arg a0) { return lean_mk_empty_byte_array(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_push(lean_obj_arg a0, uint8_t a1) { return lean_byte_array_push(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_size(lean_obj_arg a0) { return lean_byte_array_size(a0); }
LEAN_EXPORT size_t lean_native_rt_sarray_size(lean_obj_arg a0) { return lean_sarray_size(a0); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_uget(lean_obj_arg a0, size_t a1) { return lean_byte_array_uget(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_get(lean_obj_arg a0, lean_obj_arg a1) { return lean_byte_array_get(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_byte_array_fget(lean_obj_arg a0, lean_obj_arg a1) { return lean_byte_array_fget(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_uset(lean_obj_arg a0, size_t a1, uint8_t a2) { return lean_byte_array_uset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_set(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2) { return lean_byte_array_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_fset(lean_obj_arg a0, lean_obj_arg a1, uint8_t a2) { return lean_byte_array_fset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_push(lean_obj_arg a0, lean_obj_arg a1) { return lean_array_push(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fget(lean_obj_arg a0, lean_obj_arg a1) { return lean_array_fget(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_get(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_get(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fset(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_fset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_set(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_uset(lean_obj_arg a0, size_t a1, lean_obj_arg a2) { return lean_array_uset(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_pop(lean_obj_arg a0) { return lean_array_pop(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fswap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_fswap(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_swap(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_swap(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_mk_array(lean_obj_arg a0, lean_obj_arg a1) { return lean_mk_array(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_sub(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_sub(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mul(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_mul(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_div(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_div(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_mod(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_mod(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_nat_dec_lt(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_dec_lt(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_land(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_land(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lor(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_lor(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_lxor(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_lxor(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftl(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_shiftl(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftr(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_shiftr(a0, a1); }
LEAN_EXPORT size_t lean_native_rt_usize_of_nat(lean_obj_arg a0) { return lean_usize_of_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint64_to_nat(uint64_t a0) { return lean_uint64_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint32_to_nat(uint32_t a0) { return lean_uint32_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint8_to_nat(uint8_t a0) { return lean_uint8_to_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_usize_to_nat(size_t a0) { return lean_usize_to_nat(a0); }
LEAN_EXPORT uint64_t lean_native_rt_uint64_of_nat(lean_obj_arg a0) { return lean_uint64_of_nat(a0); }
LEAN_EXPORT uint32_t lean_native_rt_uint32_of_nat(lean_obj_arg a0) { return lean_uint32_of_nat(a0); }
LEAN_EXPORT uint8_t lean_native_rt_uint8_of_nat(lean_obj_arg a0) { return lean_uint8_of_nat(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_mk_ref(lean_obj_arg a0) { return lean_st_mk_ref(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_get(lean_obj_arg a0) { return lean_st_ref_get(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_swap(lean_obj_arg a0, lean_obj_arg a1) { return lean_st_ref_swap(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_take(lean_obj_arg a0) { return lean_st_ref_take(a0); }
LEAN_EXPORT void lean_native_rt_ctor_set_usize(lean_obj_arg a0, unsigned a1, size_t a2) { lean_ctor_set_usize(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_alloc_closure(void* a0, unsigned a1, unsigned a2) { return lean_alloc_closure(a0, a1, a2); }
LEAN_EXPORT void lean_native_rt_closure_set(lean_obj_arg a0, unsigned a1, lean_obj_arg a2) { lean_closure_set(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_1(lean_obj_arg a0, lean_obj_arg a1) { return lean_apply_1(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_2(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_apply_2(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_3(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3) { return lean_apply_3(a0, a1, a2, a3); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_4(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4) { return lean_apply_4(a0, a1, a2, a3, a4); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_5(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5) { return lean_apply_5(a0, a1, a2, a3, a4, a5); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_6(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6) { return lean_apply_6(a0, a1, a2, a3, a4, a5, a6); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_7(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7) { return lean_apply_7(a0, a1, a2, a3, a4, a5, a6, a7); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_8(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8) { return lean_apply_8(a0, a1, a2, a3, a4, a5, a6, a7, a8); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_9(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9) { return lean_apply_9(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_10(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10) { return lean_apply_10(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_11(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11) { return lean_apply_11(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_12(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12) { return lean_apply_12(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_13(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13) { return lean_apply_13(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_14(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14) { return lean_apply_14(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_15(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15) { return lean_apply_15(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15); }
LEAN_EXPORT lean_obj_res lean_native_rt_apply_16(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, lean_obj_arg a5, lean_obj_arg a6, lean_obj_arg a7, lean_obj_arg a8, lean_obj_arg a9, lean_obj_arg a10, lean_obj_arg a11, lean_obj_arg a12, lean_obj_arg a13, lean_obj_arg a14, lean_obj_arg a15, lean_obj_arg a16) { return lean_apply_16(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_fget_borrowed(lean_obj_arg a0, lean_obj_arg a1) { return lean_array_fget_borrowed(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_get_borrowed(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_array_get_borrowed(a0, a1, a2); }
LEAN_EXPORT lean_obj_res lean_native_rt_array_mk(lean_obj_arg a0) { return lean_array_mk(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_copy_slice(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4, uint8_t a5) { return lean_byte_array_copy_slice(a0, a1, a2, a3, a4, a5); }
LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_mk(lean_obj_arg a0) { return lean_byte_array_mk(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_get_stderr(void) { return lean_get_stderr(); }
LEAN_EXPORT lean_obj_res lean_native_rt_get_stdout(void) { return lean_get_stdout(); }
LEAN_EXPORT uint8_t lean_native_rt_int32_dec_eq(uint32_t a0, uint32_t a1) { return lean_int32_dec_eq(a0, a1); }
LEAN_EXPORT uint32_t lean_native_rt_int32_of_int(lean_obj_arg a0) { return lean_int32_of_int(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_int32_to_int(uint32_t a0) { return lean_int32_to_int(a0); }
LEAN_EXPORT uint64_t lean_native_rt_int64_of_int(lean_obj_arg a0) { return lean_int64_of_int(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_add(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_add(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_int_dec_eq(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_dec_eq(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_int_dec_le(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_dec_le(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_int_dec_lt(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_dec_lt(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_int_dec_nonneg(lean_obj_arg a0) { return lean_int_dec_nonneg(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_div(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_div(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_ediv(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_ediv(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_emod(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_emod(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_mod(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_mod(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_mul(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_mul(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_neg(lean_obj_arg a0) { return lean_int_neg(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_int_sub(lean_obj_arg a0, lean_obj_arg a1) { return lean_int_sub(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_io_getenv(lean_obj_arg a0) { return lean_io_getenv(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_io_mono_ms_now(void) { return lean_io_mono_ms_now(); }
LEAN_EXPORT lean_obj_res lean_native_rt_io_mono_nanos_now(void) { return lean_io_mono_nanos_now(); }
LEAN_EXPORT lean_obj_res lean_native_rt_io_rename(lean_obj_arg a0, lean_obj_arg a1) { return lean_io_rename(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_abs(lean_obj_arg a0) { return lean_nat_abs(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_gcd(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_gcd(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_log2(lean_obj_arg a0) { return lean_nat_log2(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_pow(lean_obj_arg a0, lean_obj_arg a1) { return lean_nat_pow(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_nat_to_int(lean_obj_arg a0) { return lean_nat_to_int(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_obj_tag_nat(lean_obj_arg a0) { return lean_obj_tag_nat(a0); }
LEAN_EXPORT uint8_t lean_native_rt_sarray_dec_eq(lean_obj_arg a0, lean_obj_arg a1) { return lean_sarray_dec_eq(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_st_ref_ptr_eq(lean_obj_arg a0, lean_obj_arg a1) { return lean_st_ref_ptr_eq(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_st_ref_put(lean_obj_arg a0, lean_obj_arg a1) { return lean_st_ref_put(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_append(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_append(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_string_dec_eq(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_dec_eq(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_string_dec_lt(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_dec_lt(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_from_utf8_unchecked(lean_obj_arg a0) { return lean_string_from_utf8_unchecked(a0); }
LEAN_EXPORT uint64_t lean_native_rt_string_hash(lean_obj_arg a0) { return lean_string_hash(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_length(lean_obj_arg a0) { return lean_string_length(a0); }
LEAN_EXPORT uint8_t lean_native_rt_string_memcmp(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2, lean_obj_arg a3, lean_obj_arg a4) { return lean_string_memcmp(a0, a1, a2, a3, a4); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_mk(lean_obj_arg a0) { return lean_string_mk(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_push(lean_obj_arg a0, uint32_t a1) { return lean_string_push(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_to_utf8(lean_obj_arg a0) { return lean_string_to_utf8(a0); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_byte_size(lean_obj_arg a0) { return lean_string_utf8_byte_size(a0); }
LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_utf8_get(a0, a1); }
LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get_fast(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_utf8_get_fast(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_utf8_next(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next_fast(lean_obj_arg a0, lean_obj_arg a1) { return lean_string_utf8_next_fast(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_set(lean_obj_arg a0, lean_obj_arg a1, uint32_t a2) { return lean_string_utf8_set(a0, a1, a2); }
LEAN_EXPORT uint8_t lean_native_rt_string_validate_utf8(lean_obj_arg a0) { return lean_string_validate_utf8(a0); }
LEAN_EXPORT uint16_t lean_native_rt_uint16_shift_left(uint16_t a0, uint16_t a1) { return lean_uint16_shift_left(a0, a1); }
LEAN_EXPORT uint16_t lean_native_rt_uint16_shift_right(uint16_t a0, uint16_t a1) { return lean_uint16_shift_right(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_uint16_to_nat(uint16_t a0) { return lean_uint16_to_nat(a0); }
LEAN_EXPORT uint32_t lean_native_rt_uint16_to_uint32(uint16_t a0) { return lean_uint16_to_uint32(a0); }
LEAN_EXPORT uint8_t lean_native_rt_uint16_to_uint8(uint16_t a0) { return lean_uint16_to_uint8(a0); }
LEAN_EXPORT uint32_t lean_native_rt_uint32_complement(uint32_t a0) { return lean_uint32_complement(a0); }
LEAN_EXPORT size_t lean_native_rt_uint32_to_usize(uint32_t a0) { return lean_uint32_to_usize(a0); }
LEAN_EXPORT uint64_t lean_native_rt_uint64_mix_hash(uint64_t a0, uint64_t a1) { return lean_uint64_mix_hash(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_uint8_shift_left(uint8_t a0, uint8_t a1) { return lean_uint8_shift_left(a0, a1); }
LEAN_EXPORT uint8_t lean_native_rt_uint8_shift_right(uint8_t a0, uint8_t a1) { return lean_uint8_shift_right(a0, a1); }
LEAN_EXPORT uint16_t lean_native_rt_uint8_to_uint16(uint8_t a0) { return lean_uint8_to_uint16(a0); }
LEAN_EXPORT uint32_t lean_native_rt_uint8_to_uint32(uint8_t a0) { return lean_uint8_to_uint32(a0); }

/* Hybrid scalar entry, separate from the lean.h shim table. Adjacent chunks
   share one endpoint; the compiler supplies every cut, including the final n.
   Zero requests inline sequential replay by the caller (also safe on a real
   zero sum). No callbacks, Lean objects or worker-side allocation. */
enum { LN_POOL_CAP = 16 };
static atomic_uint ln_pool_active;
typedef struct {
    uint64_t lo, hi, result;
    atomic_uint ready;
} ln_pool_slot;

static void *ln_pool_worker(void *arg) {
    ln_pool_slot *slot = arg;
    uint64_t sum = 0;
    for (uint64_t i = slot->lo; i < slot->hi; ++i) sum += i * i;
    slot->result = sum;
    atomic_store_explicit(&slot->ready, 1, memory_order_release);
    return NULL;
}

/* These two stay visible after the builtin-bitcode link, which makes the runtime private to lnir.o: a boxed wrapper
   with 17 parameters is left to stock.o, which calls them. ELF needs `retain` for this, Mach-O has only `used`.
   `weak`: a program may export a function under one of these names; its definition wins, as with stock Lean. */
#if defined(__ELF__)
__attribute__((used, retain, weak))
#else
__attribute__((used, weak))
#endif
uint64_t ln_pool_sumsq(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t), ln_pool_eqwork(uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t ln_pool_sumsq(uint64_t n, uint64_t w,
    uint64_t b1, uint64_t b2, uint64_t b3, uint64_t b4, uint64_t b5,
    uint64_t b6, uint64_t b7, uint64_t b8, uint64_t b9, uint64_t b10,
    uint64_t b11, uint64_t b12, uint64_t b13, uint64_t b14, uint64_t b15) {
    if (w < 2 || w > LN_POOL_CAP) return 0;
    long hw = sysconf(_SC_NPROCESSORS_ONLN);
    if (hw < (long)w) return 0;
    uint64_t edges[LN_POOL_CAP + 1] = {0, b1, b2, b3, b4, b5, b6, b7, b8,
        b9, b10, b11, b12, b13, b14, b15, n};
    edges[w] = n;
    ln_pool_slot slots[LN_POOL_CAP];
    for (unsigned i = 0; i < w; ++i) {
        if (edges[i] >= edges[i + 1]) return 0;
        slots[i].lo = edges[i];
        slots[i].hi = edges[i + 1];
        atomic_init(&slots[i].ready, 0);
    }

    unsigned idle = 0;
    if (!atomic_compare_exchange_strong(&ln_pool_active, &idle, (unsigned)w)) return 0;
    pthread_t threads[LN_POOL_CAP];
    unsigned started = 1;
    for (; started < w; ++started)
        if (pthread_create(&threads[started], NULL, ln_pool_worker, &slots[started])) break;
    if (started == w) ln_pool_worker(&slots[0]);
    /* Never unwind a stack slot still owned by a worker, even on partial spawn. */
    for (unsigned i = 1; i < started; ++i)
        if (pthread_join(threads[i], NULL)) abort();
    atomic_store_explicit(&ln_pool_active, 0, memory_order_release);
    if (started != w) return 0;

    uint64_t sum = 0;
    for (unsigned i = 0; i < w; ++i) {
        if (!atomic_load_explicit(&slots[i].ready, memory_order_acquire)) return 0;
        sum += slots[i].result;
    }
    return sum;
}

/* Equal-work Stage C2 kernel (WL-PAR-MIXSUM). Separate hybrid project entry,
   outside the 165 lean.h forwarders, sibling of `ln_pool_sumsq`.

   `ln_eqwork_chunk` is the only compiled reduction in the fixture. The
   sequential arm calls `ln_pool_eqwork` with W = 1, which runs that loop
   inline over [0, n); the parallel arm calls the same entry with W = 2..16,
   which runs the same loop once per chunk from W threads. Per-index work is a
   SplitMix64 finalizer: no closed form exists, so no compiler can fold the
   loop to O(1). `#pragma clang loop vectorize(disable)` keeps the per-index
   cost scalar and the disassembly signature stable.

   Workers receive only C stack slots, never `lean_object*`, shared mutable
   heap objects or borrowed `ByteArray` slices, exactly as `ln_pool_sumsq`. */
enum { LN_EQWORK_CAP = 16 };
static atomic_uint ln_eqwork_active;
#if defined(__cplusplus)
#define LN_EQWORK_THREAD_LOCAL thread_local
#else
#define LN_EQWORK_THREAD_LOCAL _Thread_local
#endif
static LN_EQWORK_THREAD_LOCAL unsigned ln_eqwork_status;
typedef struct {
    uint64_t lo, hi, result;
    atomic_uint ready;
} ln_eqwork_slot;

/* Refusal: publish the reason on the calling thread and return the sentinel 0. */
static uint64_t ln_eqwork_refuse(unsigned code) {
    ln_eqwork_status = code;
    return 0;
}

__attribute__((noinline, used))
uint64_t ln_eqwork_chunk(uint64_t lo, uint64_t hi) {
    uint64_t acc = 0;
#pragma clang loop vectorize(disable)
    for (uint64_t i = lo; i < hi; ++i) {
        uint64_t z = i + 0x9E3779B97F4A7C15ULL;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        z = z ^ (z >> 31);
        acc += z;
    }
    return acc;
}

static void *ln_eqwork_worker(void *arg) {
    ln_eqwork_slot *slot = arg;
    slot->result = ln_eqwork_chunk(slot->lo, slot->hi);
    atomic_store_explicit(&slot->ready, 1, memory_order_release);
    return NULL;
}

/* Status codes read by `ln_pool_eqwork_status`: 0 ok, 1 W outside 1..16,
   2 online CPUs below W, 3 non-increasing cut, 4 pool already active,
   5 pthread_create short of W, 6 slot not published after join. The word is
   thread-local, so a nested refusal cannot overwrite the outer caller's code. */
uint64_t ln_pool_eqwork(uint64_t n, uint64_t w,
    uint64_t b1, uint64_t b2, uint64_t b3, uint64_t b4, uint64_t b5,
    uint64_t b6, uint64_t b7, uint64_t b8, uint64_t b9, uint64_t b10,
    uint64_t b11, uint64_t b12, uint64_t b13, uint64_t b14, uint64_t b15) {
    if (w < 1 || w > LN_EQWORK_CAP) return ln_eqwork_refuse(1);
    long hw = sysconf(_SC_NPROCESSORS_ONLN);
    if (hw < (long)w) return ln_eqwork_refuse(2);
    uint64_t edges[LN_EQWORK_CAP + 1] = {0, b1, b2, b3, b4, b5, b6, b7, b8,
        b9, b10, b11, b12, b13, b14, b15, n};
    edges[w] = n;
    ln_eqwork_slot slots[LN_EQWORK_CAP];
    for (unsigned i = 0; i < w; ++i) {
        if (edges[i] >= edges[i + 1]) return ln_eqwork_refuse(3);
        slots[i].lo = edges[i];
        slots[i].hi = edges[i + 1];
        atomic_init(&slots[i].ready, 0);
    }
    /* W = 1 is the sequential arm: same kernel, one chunk, no team. */
    if (w == 1) {
        uint64_t total = ln_eqwork_chunk(slots[0].lo, slots[0].hi);
        ln_eqwork_status = 0;
        return total;
    }

    unsigned idle = 0;
    if (!atomic_compare_exchange_strong(&ln_eqwork_active, &idle, (unsigned)w))
        return ln_eqwork_refuse(4);
    pthread_t threads[LN_EQWORK_CAP];
    unsigned started = 1;
    for (; started < w; ++started)
        if (pthread_create(&threads[started], NULL, ln_eqwork_worker, &slots[started])) break;
    if (started == w) ln_eqwork_worker(&slots[0]);
    /* Never unwind a stack slot still owned by a worker, even on partial spawn. */
    for (unsigned i = 1; i < started; ++i)
        if (pthread_join(threads[i], NULL)) abort();
    atomic_store_explicit(&ln_eqwork_active, 0, memory_order_release);
    if (started != w) return ln_eqwork_refuse(5);

    uint64_t sum = 0;
    for (unsigned i = 0; i < w; ++i) {
        if (!atomic_load_explicit(&slots[i].ready, memory_order_acquire))
            return ln_eqwork_refuse(6);
        sum += slots[i].result;
    }
    ln_eqwork_status = 0;
    return sum;
}

/* Reason code of the most recent `ln_pool_eqwork` call made by this thread.
   The `ignored` argument matches the Lean declaration, which passes the digest
   so the call site stays open; the callee discards it. */
uint64_t ln_pool_eqwork_status(uint64_t ignored) {
    (void)ignored;
    return (uint64_t)ln_eqwork_status;
}
#ifdef __cplusplus
}
#endif

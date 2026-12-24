/* Support for the array loop experiment: the primitives of
   `Array UInt32` on 4-byte slots (`LeanNative.Dataflow.PackArrays`). A packed array is a
   `lean_sarray_object` with element size 4, so reference counting, sharing between threads and
   freeing are the runtime's own. */
#include <lean/lean.h>
#include <string.h>

typedef lean_object obj;
#define DATA(a) ((uint32_t *)(void *)lean_to_sarray(a)->m_data)

static __attribute__((noinline)) obj *resized(obj *a, size_t cap) {
    size_t n = lean_sarray_size(a);
    obj *r = lean_alloc_sarray(4, n, cap);
    memcpy(DATA(r), DATA(a), n * 4);
    lean_dec_ref(a);
    return r;
}
static inline obj *exclusive(obj *a) {
    return LEAN_LIKELY(lean_is_exclusive(a)) ? a : resized(a, lean_sarray_capacity(a));
}

obj *lean_native_e3_empty(b_lean_obj_arg n) {
    if (!lean_is_scalar(n)) lean_internal_panic_out_of_memory();
    return lean_alloc_sarray(4, 0, lean_unbox(n));
}
obj *lean_native_e3_push(obj *a, uint32_t v) {
    size_t n = lean_sarray_size(a), cap = lean_sarray_capacity(a);
    if (LEAN_UNLIKELY(n == cap)) a = resized(a, cap * 2 + 4);
    else a = exclusive(a);
    DATA(a)[n] = v;
    lean_sarray_set_size(a, n + 1);
    return a;
}
uint32_t lean_native_e3_uget(b_lean_obj_arg a, size_t i) { return DATA(a)[i]; }
uint32_t lean_native_e3_fget(b_lean_obj_arg a, b_lean_obj_arg i) { return DATA(a)[lean_unbox(i)]; }
uint32_t lean_native_e3_get_bang(uint32_t d, b_lean_obj_arg a, b_lean_obj_arg i) {
    if (LEAN_LIKELY(lean_is_scalar(i) && lean_unbox(i) < lean_sarray_size(a))) return DATA(a)[lean_unbox(i)];
    obj *r = lean_array_get_panic(lean_box_uint32(d));
    uint32_t v = lean_unbox_uint32(r);
    lean_dec(r);
    return v;
}
obj *lean_native_e3_size(b_lean_obj_arg a) { return lean_box(lean_sarray_size(a)); }
size_t lean_native_e3_usize(b_lean_obj_arg a) { return lean_sarray_size(a); }
obj *lean_native_e3_uset(obj *a, size_t i, uint32_t v) {
    a = exclusive(a);
    DATA(a)[i] = v;
    return a;
}
obj *lean_native_e3_fset(obj *a, b_lean_obj_arg i, uint32_t v) { return lean_native_e3_uset(a, lean_unbox(i), v); }
obj *lean_native_e3_set_bang(obj *a, b_lean_obj_arg i, uint32_t v) {
    if (LEAN_LIKELY(lean_is_scalar(i) && lean_unbox(i) < lean_sarray_size(a))) return lean_native_e3_uset(a, lean_unbox(i), v);
    return lean_array_set_panic(a, lean_box_uint32(v));
}
obj *lean_native_e3_pop(obj *a) {
    a = exclusive(a);
    size_t n = lean_sarray_size(a);
    if (n) lean_sarray_set_size(a, n - 1);
    return a;
}
obj *lean_native_e3_replicate(obj *n, uint32_t v) {
    if (!lean_is_scalar(n)) lean_internal_panic_out_of_memory();
    size_t k = lean_unbox(n);
    obj *r = lean_alloc_sarray(4, k, k);
    for (size_t i = 0; i < k; i++) DATA(r)[i] = v;
    return r;
}
/* `a` with room for `n + extra` elements, not shared. */
static inline obj *reserve(obj *a, size_t n, size_t extra) {
    size_t cap = lean_sarray_capacity(a);
    if (extra <= cap - n) return exclusive(a);
    return resized(a, n + extra > cap * 2 ? n + extra : cap * 2);
}
obj *lean_native_e3_append(obj *a, obj *b) {
    size_t n = lean_sarray_size(a), m = lean_sarray_size(b);
    a = reserve(a, n, m);
    memcpy(DATA(a) + n, DATA(b), m * 4);
    lean_sarray_set_size(a, n + m);
    lean_dec_ref(b);
    return a;
}
obj *lean_native_e3_extract(obj *a, obj *lo, obj *hi) {
    size_t n = lean_sarray_size(a), i = n, j = n;
    if (lean_is_scalar(lo) && lean_unbox(lo) < n) i = lean_unbox(lo);
    if (lean_is_scalar(hi) && lean_unbox(hi) < n) j = lean_unbox(hi);
    size_t k = i < j ? j - i : 0;
    obj *r = lean_alloc_sarray(4, k, k);
    memcpy(DATA(r), DATA(a) + i, k * 4);
    lean_dec_ref(a);
    lean_dec(lo);
    lean_dec(hi);
    return r;
}
obj *lean_native_e3_swap(obj *a, b_lean_obj_arg i, b_lean_obj_arg j) {
    a = exclusive(a);
    uint32_t *x = DATA(a) + lean_unbox(i), *y = DATA(a) + lean_unbox(j), t = *x;
    *x = *y;
    *y = t;
    return a;
}
obj *lean_native_e3_swap_in_bounds(obj *a, b_lean_obj_arg i, b_lean_obj_arg j) {
    size_t n = lean_sarray_size(a);
    if (!lean_is_scalar(i) || !lean_is_scalar(j) || lean_unbox(i) >= n || lean_unbox(j) >= n) return a;
    return lean_native_e3_swap(a, i, j);
}
obj *lean_native_e3_reverse(obj *a) {
    a = exclusive(a);
    for (size_t i = 0, j = lean_sarray_size(a); i + 1 < j; i++) {
        uint32_t t = DATA(a)[i];
        DATA(a)[i] = DATA(a)[--j];
        DATA(a)[j] = t;
    }
    return a;
}
obj *lean_native_e3_to_list(obj *a) {
    obj *r = lean_box(0);
    for (size_t i = lean_sarray_size(a); i-- > 0;) {
        obj *c = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(c, 0, lean_box_uint32(DATA(a)[i]));
        lean_ctor_set(c, 1, r);
        r = c;
    }
    lean_dec_ref(a);
    return r;
}
obj *lean_native_e3_of_list(obj *l) {
    obj *r = lean_alloc_sarray(4, 0, 4);
    for (obj *c = l; !lean_is_scalar(c); c = lean_ctor_get(c, 1))
        r = lean_native_e3_push(r, lean_unbox_uint32(lean_ctor_get(c, 0)));
    lean_dec(l);
    return r;
}

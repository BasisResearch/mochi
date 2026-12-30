/* zlib's public buffer API. Lean ships libz without the development headers.
   No state survives the call. The caller bounds the decoded size before entry. */
#include <lean/lean.h>
extern int compress2(unsigned char *, unsigned long *, const unsigned char *, unsigned long, int);
extern int uncompress2(unsigned char *, unsigned long *, const unsigned char *, unsigned long *);

static lean_obj_res result(lean_obj_arg buf, unsigned long n, int ok) {
    if (!ok) {
        lean_dec(buf);
        return lean_io_result_mk_ok(lean_box(0));
    }
    lean_sarray_set_size(buf, n);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, buf);
    return lean_io_result_mk_ok(some);
}

LEAN_EXPORT lean_obj_res mochi_pack(b_lean_obj_arg input) {
    unsigned long n = lean_sarray_size(input);
    /* If the stream would grow, keep the original. */
    lean_object *out = lean_alloc_sarray(1, 0, n);
    int rc = compress2(lean_sarray_cptr(out), &n, lean_sarray_cptr(input),
                       lean_sarray_size(input), 3);
    return result(out, n, rc == 0);
}

LEAN_EXPORT lean_obj_res mochi_unpack(b_lean_obj_arg input, uint32_t size) {
    unsigned long n = size, used = lean_sarray_size(input);
    lean_object *out = lean_alloc_sarray(1, 0, n);
    int rc = uncompress2(lean_sarray_cptr(out), &n, lean_sarray_cptr(input), &used);
    return result(out, n, rc == 0 && n == size && used == lean_sarray_size(input));
}

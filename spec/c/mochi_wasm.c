/* Lean v4.34 IO functions take no world argument and return an IO result
   (ctor 0 = ok, 1 = error).
   Build glue for the wasm spike (docs/wasm-spike.md): memory probes for the
   benchmark driver, and C entry points that JavaScript calls. Trusted;
   listed in docs/TCB.md. No logic: it converts buffers and calls the Lean
   exports of MochiWasm.lean. */
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

#ifdef __EMSCRIPTEN__
#include <emscripten.h>
#include <emscripten/heap.h>
#include <malloc.h>
static lean_object *io_u64(uint64_t x) { return lean_io_result_mk_ok(lean_box_uint64(x)); }
lean_object *mochi_w_peak(void) { return io_u64((uint64_t)emscripten_get_heap_size()); }
lean_object *mochi_w_cur(void) { struct mallinfo mi = mallinfo(); return io_u64((uint64_t)mi.uordblks); }
#define KEEP EMSCRIPTEN_KEEPALIVE
#else
#include <sys/resource.h>
#ifdef __APPLE__
#include <mach/mach.h>
#endif
static lean_object *io_u64(uint64_t x) { return lean_io_result_mk_ok(lean_box_uint64(x)); }
static uint64_t peak_raw(void) {
  struct rusage r; getrusage(RUSAGE_SELF, &r);
#ifdef __APPLE__
  return (uint64_t)r.ru_maxrss;
#else
  return (uint64_t)r.ru_maxrss * 1024;
#endif
}
static uint64_t cur_raw(void) {
#ifdef __APPLE__
  struct mach_task_basic_info info; mach_msg_type_number_t n = MACH_TASK_BASIC_INFO_COUNT;
  if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&info, &n) == KERN_SUCCESS)
    return info.resident_size;
#endif
  return 0;
}
lean_object *mochi_w_peak(void) { return io_u64(peak_raw()); }
lean_object *mochi_w_cur(void) { return io_u64(cur_raw()); }
#define KEEP
#endif

/* ---- JS entry points (wasm build only uses these) ---- */

extern lean_object *initialize_mochi_MochiWasm(uint8_t builtin);
extern void lean_init_task_manager(void);

/* What the generated `main` does before `run_main`; 0 on success. */
KEEP int mochi_js_init(void) {
  lean_object *res = initialize_mochi_MochiWasm(1);
  lean_io_mark_end_initialization();
  if (!lean_io_result_is_ok(res)) { lean_io_result_show_error(res); lean_dec(res); return 1; }
  lean_dec_ref(res);
  lean_init_task_manager();
  return 0;
}

extern lean_object *mochi_w_load(lean_obj_arg ck, lean_obj_arg objs, lean_obj_arg log);
extern lean_object *mochi_w_query(lean_obj_arg q);
extern lean_object *mochi_w_ckpt(lean_obj_arg objs, lean_obj_arg log);
extern lean_object *mochi_w_unload(void);
extern lean_object *mochi_w_index(void);

static lean_object *ba_of(const uint8_t *p, size_t n) {
  lean_object *a = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(a), p, n);
  return a;
}

static uint8_t *g_out = NULL;
static size_t g_out_len = 0;

static void set_out(const uint8_t *p, size_t n) {
  free(g_out);
  g_out = malloc(n + 1);
  if (n) memcpy(g_out, p, n);
  g_out[n] = 0;
  g_out_len = n;
}

KEEP uint8_t *mochi_js_out(void) { return g_out; }
KEEP size_t mochi_js_out_len(void) { return g_out_len; }

/* Returns 0 on success; the error text is in mochi_js_out. */
KEEP int mochi_js_load(const uint8_t *ck, size_t ckn, const uint8_t *objs, size_t on,
                       const uint8_t *log, size_t ln) {
  lean_object *a = ba_of(ck, ckn), *b = ba_of(objs, on), *c = ba_of(log, ln);
  lean_object *r = mochi_w_load(a, b, c);
  if (lean_io_result_is_error(r)) { lean_dec(r); set_out((const uint8_t *)"io error", 8); return 2; }
  lean_object *s = lean_io_result_get_value(r);
  size_t n = lean_string_size(s) - 1;
  set_out((const uint8_t *)lean_string_cstr(s), n);
  lean_dec(r);
  return n == 0 ? 0 : 1;
}

static int out_ba(lean_object *r) {
  if (lean_io_result_is_error(r)) { lean_dec(r); set_out((const uint8_t *)"io error", 8); return 2; }
  lean_object *s = lean_io_result_get_value(r);
  set_out(lean_sarray_cptr(s), lean_sarray_size(s));
  lean_dec(r);
  return 0;
}

/* Query: tab-separated words, NUL-terminated. Output in mochi_js_out. */
KEEP int mochi_js_query(const char *q) {
  lean_object *s = lean_mk_string(q);
  lean_object *r = mochi_w_query(s);
  return out_ba(r);
}

KEEP int mochi_js_ckpt(const uint8_t *objs, size_t on, const uint8_t *log, size_t ln) {
  lean_object *b = ba_of(objs, on), *c = ba_of(log, ln);
  lean_object *r = mochi_w_ckpt(b, c);
  return out_ba(r);
}

/* Build the forge index; 0 on success. */
KEEP int mochi_js_index(void) {
  lean_object *r = mochi_w_index();
  int ok = lean_io_result_is_ok(r) && lean_unbox(lean_io_result_get_value(r));
  lean_dec(r);
  return ok ? 0 : 1;
}

KEEP void mochi_js_unload(void) { lean_dec(mochi_w_unload()); }

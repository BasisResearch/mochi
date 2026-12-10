/* Read-only file mappings for the on-disk index (C27 S1, Mochi/Disk/Mmap.lean,
   listed in docs/TCB.md). Contract: `mochi_mmap_open` maps a file read-only and
   its model (Mmap.model) is the file's bytes at open; the size is fixed then.
   Every accessor checks its bounds and returns exactly the value of its Lean
   body (Mmap.lean) over those bytes. The mapping lives as long as the Lean
   object; the finalizer unmaps it. Files read this way are append-only, so the
   bytes under the size never change while mapped. */
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>

typedef struct { const uint8_t *p; uint64_t n; } mochi_map;

static lean_external_class *map_class;
static pthread_once_t map_once = PTHREAD_ONCE_INIT;

static void map_finalize(void *o) {
  mochi_map *m = (mochi_map *)o;
  if (m->n > 0) munmap((void *)m->p, (size_t)m->n);
  free(m);
}
static void map_foreach(void *o, b_lean_obj_arg f) { (void)o; (void)f; }
static void map_init(void) { map_class = lean_register_external_class(map_finalize, map_foreach); }

static inline mochi_map *M(b_lean_obj_arg o) { return (mochi_map *)lean_get_external_data(o); }

/* A Nat argument as an offset: a big number (not a scalar) is past any file. */
static inline uint64_t off(b_lean_obj_arg n) { return lean_is_scalar(n) ? (uint64_t)lean_unbox(n) : UINT64_MAX; }

/* [i, i+n) clamped to [0, size), as ByteArray.extract i (i+n) does. */
static inline void clamp(const mochi_map *m, uint64_t i, uint64_t n, uint64_t *s, uint64_t *len) {
  uint64_t a = i < m->n ? i : m->n;
  uint64_t rest = m->n - a;
  *s = a;
  *len = n < rest ? n : rest;
}

LEAN_EXPORT lean_obj_res mochi_mmap_open(b_lean_obj_arg path, lean_obj_arg w) {
  pthread_once(&map_once, map_init);
  int fd;
  do fd = open(lean_string_cstr(path), O_RDONLY | O_CLOEXEC); while (fd < 0 && errno == EINTR);
  if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, path));
  struct stat st;
  if (fstat(fd, &st) != 0) { int e = errno; close(fd); return lean_io_result_mk_error(lean_decode_io_error(e, path)); }
  mochi_map *m = (mochi_map *)malloc(sizeof(mochi_map));
  if (!m) { close(fd); return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, path)); }
  m->n = (uint64_t)st.st_size;
  m->p = NULL;
  if (m->n > 0) {
    void *p = mmap(NULL, (size_t)m->n, PROT_READ, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) { int e = errno; close(fd); free(m); return lean_io_result_mk_error(lean_decode_io_error(e, path)); }
    m->p = (const uint8_t *)p;
  }
  close(fd);
  return lean_io_result_mk_ok(lean_alloc_external(map_class, m));
}

LEAN_EXPORT lean_obj_res mochi_mmap_size(b_lean_obj_arg o) { return lean_uint64_to_nat(M(o)->n); }

LEAN_EXPORT uint8_t mochi_mmap_u8(b_lean_obj_arg o, b_lean_obj_arg ni) {
  mochi_map *m = M(o);
  uint64_t i = off(ni);
  return i < m->n ? m->p[i] : 0;
}

/* Little-endian u64 at i when [i, i+8) is inside the file, else 0. */
LEAN_EXPORT lean_obj_res mochi_mmap_u64(b_lean_obj_arg o, b_lean_obj_arg ni) {
  mochi_map *m = M(o);
  uint64_t i = off(ni);
  if (m->n < 8 || i > m->n - 8) return lean_box(0);
  uint64_t r = 0;
  for (int k = 7; k >= 0; k--) r = (r << 8) | m->p[i + (uint64_t)k];
  return lean_uint64_to_nat(r);
}

/* A copy of [i, i+n) clamped: the only copy out of the mapping. */
static lean_obj_res slice(mochi_map *m, uint64_t i, uint64_t n) {
  uint64_t s, len;
  clamp(m, i, n, &s, &len);
  lean_object *r = lean_alloc_sarray(1, (size_t)len, (size_t)len);
  if (len > 0) memcpy(lean_sarray_cptr(r), m->p + s, (size_t)len);
  return r;
}

LEAN_EXPORT lean_obj_res mochi_mmap_slice(b_lean_obj_arg o, b_lean_obj_arg i, b_lean_obj_arg n) {
  return slice(M(o), off(i), off(n));
}

/* Does [i, i+n) clamped equal b, without copying. */
LEAN_EXPORT uint8_t mochi_mmap_eq(b_lean_obj_arg o, b_lean_obj_arg ni, b_lean_obj_arg nn, b_lean_obj_arg b) {
  mochi_map *m = M(o);
  uint64_t s, len;
  clamp(m, off(ni), off(nn), &s, &len);
  size_t bn = lean_sarray_size(b);
  if ((uint64_t)bn != len) return 0;
  return len == 0 || memcmp(m->p + s, lean_sarray_cptr(b), (size_t)len) == 0;
}

/* The whole model (a copy): for tests only. */
LEAN_EXPORT lean_obj_res mochi_mmap_model(b_lean_obj_arg o) {
  return slice(M(o), 0, M(o)->n);
}

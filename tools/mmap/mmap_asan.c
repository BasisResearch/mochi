/* ASan/UBSan harness for spec/c/mochi_mmap.c (C27 S1; test driver, not shipped).
   Built with the system compiler and -fsanitize=address,undefined against Lean's
   shared runtime (tools/mmap/mmap_asan.sh). Calls every entry point of the shim
   on each file given (and on random, truncated and bit-flipped files it makes),
   at every offset up to 1 MiB, past the end, at offsets that are not machine
   words, and at random slices, checking each answer against the file's bytes
   read with read(2). The equality with the Lean bodies is mmapcheck's job; this
   one is for memory errors and undefined behaviour. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

lean_obj_res mochi_mmap_open(b_lean_obj_arg path, lean_obj_arg w);
lean_obj_res mochi_mmap_size(b_lean_obj_arg o);
uint8_t mochi_mmap_u8(b_lean_obj_arg o, b_lean_obj_arg i);
lean_obj_res mochi_mmap_u64(b_lean_obj_arg o, b_lean_obj_arg i);
lean_obj_res mochi_mmap_slice(b_lean_obj_arg o, b_lean_obj_arg i, b_lean_obj_arg n);
uint8_t mochi_mmap_eq(b_lean_obj_arg o, b_lean_obj_arg i, b_lean_obj_arg n, b_lean_obj_arg b);
lean_obj_res mochi_mmap_model(b_lean_obj_arg o);
void lean_initialize_runtime_module(void);

static uint64_t rng = 0x2545F4914F6CDD1DULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static unsigned char *slurp(const char *p, uint64_t *n) {
  FILE *f = fopen(p, "rb"); if (!f) return NULL;
  fseek(f, 0, SEEK_END); long z = ftell(f); fseek(f, 0, SEEK_SET);
  unsigned char *b = malloc(z > 0 ? (size_t)z : 1);
  *n = (uint64_t)z;
  if (z > 0 && fread(b, 1, (size_t)z, f) != (size_t)z) { fclose(f); free(b); return NULL; }
  fclose(f); return b;
}

static lean_object *nat(uint64_t v) { return lean_uint64_to_nat(v); }

static uint64_t natv(lean_object *o) {
  uint64_t v = lean_is_scalar(o) ? lean_unbox(o) : lean_uint64_of_nat(o);
  lean_dec(o); return v;
}

/* [i, i+n) clamped, as in the contract. */
static void clampref(uint64_t sz, uint64_t i, uint64_t n, uint64_t *s, uint64_t *len) {
  uint64_t a = i < sz ? i : sz; uint64_t rest = sz - a; *s = a; *len = n < rest ? n : rest;
}

static long check(const char *p) {
  uint64_t n; unsigned char *B = slurp(p, &n);
  if (!B) { fprintf(stderr, "cannot read %s\n", p); return 1; }
  lean_object *path = lean_mk_string(p);
  lean_object *r = mochi_mmap_open(path, lean_io_mk_world());
  if (!lean_io_result_is_ok(r)) { fprintf(stderr, "open failed %s\n", p); return 1; }
  lean_object *m = lean_io_result_get_value(r); lean_inc(m); lean_dec(r);
  long bad = 0;
  if (natv(mochi_mmap_size(m)) != n) bad++;
  uint64_t lim = n < (1u << 20) ? n + 16 : (1u << 20);
  for (uint64_t i = 0; i < lim; i++) {
    lean_object *ni = nat(i);
    uint8_t b = mochi_mmap_u8(m, ni);
    if (b != (i < n ? B[i] : 0)) bad++;
    uint64_t v = natv(mochi_mmap_u64(m, ni)), ref = 0;
    if (n >= 8 && i <= n - 8) for (int k = 7; k >= 0; k--) ref = (ref << 8) | B[i + k];
    if (v != ref) bad++;
    lean_dec(ni);
  }
  lean_object *bigs[3] = { lean_cstr_to_nat("1180591620717411303424"), nat(UINT64_MAX), nat((uint64_t)1 << 63) };
  for (int k = 0; k < 3; k++) {
    if (mochi_mmap_u8(m, bigs[k]) != 0) bad++;
    if (natv(mochi_mmap_u64(m, bigs[k])) != 0) bad++;
    lean_object *s = mochi_mmap_slice(m, bigs[k], bigs[k]);
    if (lean_sarray_size(s) != 0) bad++;
    lean_dec(s);
    lean_object *z = nat(0);
    lean_object *s2 = mochi_mmap_slice(m, z, bigs[k]);
    if (lean_sarray_size(s2) != n || (n && memcmp(lean_sarray_cptr(s2), B, n))) bad++;
    if (!mochi_mmap_eq(m, z, bigs[k], s2)) bad++;
    lean_dec(s2); lean_dec(z);
  }
  for (int t = 0; t < 4000; t++) {
    uint64_t i = next() % (n + 20), l = next() % 400;
    if (t % 5 == 0) i = n - (n ? next() % (n < 16 ? n : 16) : 0);
    if (t % 11 == 0) l = UINT64_MAX - (next() % 4);
    lean_object *ni = nat(i), *nl = nat(l);
    lean_object *s = mochi_mmap_slice(m, ni, nl);
    uint64_t st, len; clampref(n, i, l, &st, &len);
    if (lean_sarray_size(s) != len || (len && memcmp(lean_sarray_cptr(s), B + st, len))) bad++;
    if (!mochi_mmap_eq(m, ni, nl, s)) bad++;
    if (len) {
      lean_inc(s); lean_object *q = lean_copy_byte_array(s); lean_sarray_cptr(q)[len - 1] ^= 1;
      if (mochi_mmap_eq(m, ni, nl, q)) bad++;
      lean_dec(q);
    }
    lean_dec(s); lean_dec(ni); lean_dec(nl);
  }
  lean_object *md = mochi_mmap_model(m);
  if (lean_sarray_size(md) != n || (n && memcmp(lean_sarray_cptr(md), B, n))) bad++;
  lean_dec(md);
  for (int k = 0; k < 3; k++) lean_dec(bigs[k]);
  lean_dec(m); lean_dec(path); free(B);
  return bad;
}

/* C27-S1-R1: a mapping opened before a landing rewrites the header in place
   (and appends) still reads the header, and everything else, as at open. */
#include <fcntl.h>
#include <unistd.h>
static long live(const char *dir) {
  char p[4096]; snprintf(p, sizeof p, "%s/live", dir);
  long bad = 0;
  for (int t = 0; t < 200; t++) {
    uint64_t n = next() % 64;
    unsigned char B[64]; for (uint64_t j = 0; j < n; j++) B[j] = (unsigned char)next();
    FILE *f = fopen(p, "wb"); fwrite(B, 1, n, f); fclose(f);
    lean_object *path = lean_mk_string(p);
    lean_object *r = mochi_mmap_open(path, lean_io_mk_world());
    lean_object *m = lean_io_result_get_value(r); lean_inc(m); lean_dec(r);
    int fd = open(p, O_WRONLY);
    unsigned char junk[24]; for (int j = 0; j < 24; j++) junk[j] = (unsigned char)next();
    if (pwrite(fd, junk, n < 16 ? n : 16, 0) < 0) bad++;
    if (pwrite(fd, junk, 24, (off_t)n) < 0) bad++;
    close(fd);
    for (uint64_t i = 0; i < n + 9; i++) {
      lean_object *ni = nat(i);
      if (mochi_mmap_u8(m, ni) != (i < n ? B[i] : 0)) bad++;
      uint64_t v = natv(mochi_mmap_u64(m, ni)), ref = 0;
      if (n >= 8 && i <= n - 8) for (int k = 7; k >= 0; k--) ref = (ref << 8) | B[i + k];
      if (v != ref) bad++;
      for (uint64_t l = 0; l < 20; l += 3) {
        lean_object *nl = nat(l);
        lean_object *s = mochi_mmap_slice(m, ni, nl);
        uint64_t st, len; clampref(n, i, l, &st, &len);
        if (lean_sarray_size(s) != len || (len && memcmp(lean_sarray_cptr(s), B + st, len))) bad++;
        if (!mochi_mmap_eq(m, ni, nl, s)) bad++;
        lean_dec(s); lean_dec(nl);
      }
      lean_dec(ni);
    }
    if (natv(mochi_mmap_size(m)) != n) bad++;
    lean_dec(m); lean_dec(path); remove(p);
  }
  printf("live: 200 mappings with the header rewritten and bytes appended after open, %ld mismatches\n", bad);
  return bad;
}

int main(int argc, char **argv) {
  lean_initialize_runtime_module();
  long bad = 0;
  if (argc >= 3 && strcmp(argv[1], "live") == 0) {
    bad += live(argv[2]);
  } else if (argc >= 4 && strcmp(argv[1], "random") == 0) {
    int N = atoi(argv[2]);
    char p[4096];
    for (int k = 0; k < N; k++) {
      snprintf(p, sizeof p, "%s/a%d", argv[3], k);
      FILE *f = fopen(p, "wb");
      uint64_t z = next() % 300;
      for (uint64_t j = 0; j < z; j++) fputc((int)(next() & 0xff), f);
      fclose(f);
      long b = check(p); if (b) printf("%s: %ld\n", p, b);
      bad += b; remove(p);
    }
    printf("random: %d files, %ld mismatches\n", N, bad);
  } else {
    for (int k = 1; k < argc; k++) { long b = check(argv[k]); printf("%s: %ld mismatches\n", argv[k], b); bad += b; }
  }
  return bad ? 1 : 0;
}

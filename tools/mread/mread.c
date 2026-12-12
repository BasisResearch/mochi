/*
 * mread: Mochi's local reader (C27-T-D1, option A). Reads a `mochi mirror`
 * copy's tables in place, through read-only mappings, and writes answers
 * straight from the mapping: no heap, no parsing beyond the mapped offsets.
 *
 * Proved against the Lean reads by Kraken (C27-T-K). Each function names the
 * Lean definition it mirrors; Lean `Nat` arithmetic is kept exact by explicit
 * bounds checks. Where speed and one-to-one mirroring differ it says so
 * (file_row: binary search over the path-sorted file table; history: two
 * fixed bitmaps).
 *
 * Build without libc (Linux x86-64 or AArch64; raw syscalls, tiny static
 * binary; openat, fstat, mmap, madvise, write, exit_group):
 *            cc -O2 -DMREAD_NOLIBC -nostdlib -static -fno-builtin
 *            -fno-stack-protector -o mread mread.c
 * or with libc (tests, ASan, macOS):  cc -O2 -o mread mread.c
 *
 * DIR is a `mochi mirror` directory: `objects`, `log`, the index in `tabs/`,
 * the reader's tables in `r/` (format 2, Mochi/Disk/RTab2.lean).
 *   mread log DIR [-n N]       `mochi log [-n N]` (default 20)
 *   mread history DIR PATH     `mochi history PATH`
 *   mread blame DIR PATH       `mochi blame PATH`
 *   mread show DIR N|PATH      `mochi show`: a change, or a file's bytes on main
 *   mread lookup|deps DIR ID   a change's payload / dependencies
 *   mread order|dump DIR       the store order / every row (tests)
 *
 * A table whose counts or spans point past its file is refused (exit 4,
 * "table damaged"), as the guarded Lean reads (Mochi/Disk/Guard.lean) are
 * `none`; on tables written by the mirror they never fire (lookupMG_ok,
 * orderMG_ok, depsAtMG_ok).
 */
#include <stdint.h>
#include <stddef.h>

/* ---------------- the system interface: five calls ---------------- */

#ifdef MREAD_NOLIBC
#if defined(__x86_64__)
static long sys3(long n, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
  return r;
}
static long sys6(long n, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}
#define SYS_OPEN_AT 257
#define SYS_FSTAT 5
#define SYS_MMAP 9
#define SYS_MADVISE 28
#define SYS_WRITE 1
#define SYS_EXIT 231
#elif defined(__aarch64__)
static long sys6(long n, long a, long b, long c, long d, long e, long f) {
  register long x8 __asm__("x8") = n;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  register long x3 __asm__("x3") = d;
  register long x4 __asm__("x4") = e;
  register long x5 __asm__("x5") = f;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory");
  return x0;
}
static long sys3(long n, long a, long b, long c) { return sys6(n, a, b, c, 0, 0, 0); }
#define SYS_OPEN_AT 56
#define SYS_FSTAT 80
#define SYS_MMAP 222
#define SYS_MADVISE 233
#define SYS_WRITE 64
#define SYS_EXIT 94
#else
#error "MREAD_NOLIBC: x86-64 or AArch64 Linux only"
#endif
#define AT_FDCWD_ (-100)
static int os_open(const char *p) { return (int)sys6(SYS_OPEN_AT, AT_FDCWD_, (long)p, 0 /* O_RDONLY */, 0, 0, 0); }
/* st_size is at byte 48 of struct stat on both x86-64 and AArch64 Linux. */
static int64_t os_size(int fd) {
  uint64_t st[24];
  if (sys3(SYS_FSTAT, fd, (long)st, 0) != 0) return -1;
  return (int64_t)st[6];
}
static const uint8_t *os_map(int fd, uint64_t n) {
  long r = sys6(SYS_MMAP, 0, (long)n, 1 /* PROT_READ */, 2 /* MAP_PRIVATE */, fd, 0);
  if (r < 0 && r > -4096) return 0;
  /* MADV_NOHUGEPAGE: a touched page maps that page, not its whole 2 MB folio
   * (peak RSS; advice only, its result is ignored). */
  sys3(SYS_MADVISE, r, (long)n, 15);
  return (const uint8_t *)r;
}
static long os_write(int fd, const void *b, uint64_t n) { return sys3(SYS_WRITE, fd, (long)b, (long)n); }
/* MADV_DONTNEED on a read-only file mapping: its pages leave this process (a later
 * read faults them in again from the page cache). Advice only; result ignored. */
static void os_drop(const uint8_t *p, uint64_t n) { sys3(SYS_MADVISE, (long)p, (long)n, 4); }
static void os_exit(int code) {
  sys3(SYS_EXIT, code, 0, 0);
  for (;;) {}
}
#else
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
static int os_open(const char *p) { return open(p, O_RDONLY); }
static int64_t os_size(int fd) {
  struct stat st;
  if (fstat(fd, &st) != 0) return -1;
  return (int64_t)st.st_size;
}
static const uint8_t *os_map(int fd, uint64_t n) {
  void *p = mmap(0, (size_t)n, PROT_READ, MAP_PRIVATE, fd, 0);
  if (p == MAP_FAILED) return 0;
#ifdef MADV_NOHUGEPAGE
  madvise(p, (size_t)n, MADV_NOHUGEPAGE);
#endif
  return (const uint8_t *)p;
}
static long os_write(int fd, const void *b, uint64_t n) { return (long)write(fd, b, (size_t)n); }
static void os_drop(const uint8_t *p, uint64_t n) { madvise((void *)p, (size_t)n, MADV_DONTNEED); }
static void os_exit(int code) { _exit(code); }
#endif

/* ---------------- output: one buffer, large writes ---------------- */

static char obuf[1 << 16];
static uint64_t olen = 0;

static void write_all(int fd, const uint8_t *b, uint64_t n) {
  while (n > 0u) {
    long w = os_write(fd, b, n);
    if (w <= 0) os_exit(3);
    b += (uint64_t)w;
    n -= (uint64_t)w;
  }
}
static void flush_out(void) { write_all(1, (const uint8_t *)obuf, olen); olen = 0; }
static void put_ch(char c) {
  if (olen == sizeof obuf) flush_out();
  obuf[olen] = c;
  olen = olen + 1u;
}
static void put_str(const char *s) { while (*s != 0) { put_ch(*s); s = s + 1; } }
static void put_u64(uint64_t v) {
  char d[20];
  int k = 0;
  do { d[k] = (char)('0' + (int)(v % 10u)); v = v / 10u; k = k + 1; } while (v != 0u);
  while (k > 0) { k = k - 1; put_ch(d[k]); }
}
/* Every mapping opened, and the bytes read from them since they were last dropped:
 * past 256 KB all are dropped, so peak memory does not grow with the answer. */
struct map;
static void tick(uint64_t n);

/* Bytes of a mapping: straight from it (large values skip the buffer). */
static void put_bytes(const uint8_t *b, uint64_t n) {
  if (n >= (1u << 18)) { /* a large value: written and dropped 256 KB at a time */
    flush_out();
    while (n > 0u) {
      uint64_t k = n < (1u << 18) ? n : (1u << 18);
      write_all(1, b, k);
      tick(k);
      b += k;
      n -= k;
    }
    return;
  }
  tick(n);
  if (n >= sizeof obuf / 2) { flush_out(); write_all(1, b, n); return; }
  while (n > 0u) { /* copied into the buffer in runs, not a call per byte */
    if (olen == sizeof obuf) flush_out();
    uint64_t k = sizeof obuf - olen;
    if (k > n) k = n;
    for (uint64_t i = 0; i < k; i++) obuf[olen + i] = (char)b[i];
    olen += k;
    b += k;
    n -= k;
  }
}

static void die3(const char *a, const char *b, const char *c, int code) {
  flush_out();
  put_str(a);
  if (b != 0) put_str(b);
  if (c != 0) put_str(c);
  put_ch('\n');
  write_all(2, (const uint8_t *)obuf, olen);
  os_exit(code);
}
static void die(const char *a, const char *b, int code) { die3(a, b, 0, code); }
static void damaged(void) { die("mread: table damaged; run `mochi mirror DIR --verify`", 0, 4); }

/* ---------------- mappings and cells ---------------- */

struct map { const uint8_t *b; uint64_t n; };

static const struct map *opened[24];
static uint64_t nopened = 0, touched = 0;
static void tick(uint64_t n) {
  touched += n;
  if (touched < (1u << 18)) return;
  for (uint64_t i = 0; i < nopened; i++) os_drop(opened[i]->b, opened[i]->n);
  touched = 0;
}

/* rdU64 B i (Mochi/Disk/Mmap.lean). */
static uint64_t rd_u64(const struct map *m, uint64_t i) {
  if (m->n < 8u || i > m->n - 8u) return 0;
  const uint8_t *p = m->b + i;
  return (uint64_t)p[0] | (uint64_t)p[1] << 8 | (uint64_t)p[2] << 16 | (uint64_t)p[3] << 24 |
         (uint64_t)p[4] << 32 | (uint64_t)p[5] << 40 | (uint64_t)p[6] << 48 | (uint64_t)p[7] << 56;
}
/* cellM m c = rdU64 m (16 + 8 * c). */
static uint64_t cell(const struct map *m, uint64_t c) {
  if (c > (UINT64_MAX - 16u) / 8u) return 0;
  return rd_u64(m, 16u + 8u * c);
}
/* cellsIn m = (size - 16) / 8 (Guard.lean). */
static uint64_t cells_in(const struct map *m) { return m->n < 16u ? 0u : (m->n - 16u) / 8u; }
/* countOk m: the header's count is within the file; else the table is damaged. */
static void need_count(const struct map *m) { if (rd_u64(m, 8u) > cells_in(m)) damaged(); }

/* ---------------- the index reads ---------------- */

#define TAB_MAGIC ((uint64_t)0x315458494843ULL * 256u * 256u + 0x4f4du)
#define TAB_MAGIC_S (TAB_MAGIC + 1u)

struct opt2 { int some; uint64_t a; uint64_t b; };

/* scanIx (cellM m) i k fuel (IxFmt). */
static struct opt2 scan_ix(const struct map *m, uint64_t i, uint64_t k, uint64_t fuel) {
  struct opt2 r = {0, 0, 0};
  for (; fuel > 0u; fuel--, k++)
    if (cell(m, 3u * k) == i) { r.some = 1; r.a = cell(m, 3u * k + 1u); r.b = cell(m, 3u * k + 2u); return r; }
  return r;
}
/* bsearch (cellM m) i lo hi fuel (IxSearch). */
static struct opt2 bsearch_ix(const struct map *m, uint64_t i, uint64_t lo, uint64_t hi, uint64_t fuel) {
  struct opt2 r = {0, 0, 0};
  for (; fuel > 0u; fuel--) {
    if (!(lo < hi)) return r;
    uint64_t mid = (lo + hi) / 2u;
    uint64_t v = cell(m, 3u * mid);
    if (v == i) { r.some = 1; r.a = cell(m, 3u * mid + 1u); r.b = cell(m, 3u * mid + 2u); return r; }
    if (v < i) lo = mid + 1u; else hi = mid;
  }
  return r;
}
/* lookupMG (Guard): lookupM behind countOk. */
static struct opt2 lookup(const struct map *m, uint64_t i) {
  need_count(m);
  uint64_t rows = rd_u64(m, 8u) / 3u;
  if (rd_u64(m, 0u) == TAB_MAGIC_S) return bsearch_ix(m, i, 0u, rows, rows + 1u);
  return scan_ix(m, i, 0u, rows);
}
/* depsAtMG (Guard): the span behind countOk and `n <= cellsIn ex - s`. */
static void put_deps(const struct map *dx, const struct map *ex, uint64_t i, char sep) {
  struct opt2 p = lookup(dx, i);
  if (!p.some) return;
  uint64_t c = cells_in(ex);
  if (p.b > (p.a > c ? 0u : c - p.a)) damaged();
  for (uint64_t j = 0; j < p.b; j++) {
    put_u64(cell(ex, p.a + j));
    if (j + 1u < p.b) put_ch(sep);
  }
}

/* ---------------- files and arguments ---------------- */

static char pbuf[4096];
static int join(const char *dir, const char *name) {
  uint64_t k = 0;
  for (; *dir != 0; dir++) { if (k + 2u >= sizeof pbuf) return 0; pbuf[k++] = *dir; }
  pbuf[k++] = '/';
  for (; *name != 0; name++) { if (k + 1u >= sizeof pbuf) return 0; pbuf[k++] = *name; }
  pbuf[k] = 0;
  return 1;
}
static const uint8_t no_bytes[1] = {0};
static int open_map(const char *dir, const char *name, struct map *m) {
  if (!join(dir, name)) return 0;
  int fd = os_open(pbuf);
  if (fd < 0) return 0;
  int64_t n = os_size(fd);
  if (n < 0) return 0;
  m->n = (uint64_t)n;
  if (m->n == 0u) { m->b = no_bytes; return 1; }
  m->b = os_map(fd, m->n);
  if (m->b != 0 && nopened < sizeof opened / sizeof opened[0]) opened[nopened++] = m;
  return m->b != 0;
}
static int parse_u64(const char *s, uint64_t *out) {
  uint64_t v = 0;
  if (*s == 0) return 0;
  for (; *s != 0; s++) {
    if (*s < '0' || *s > '9') return 0;
    uint64_t d = (uint64_t)(*s - '0');
    if (v > (UINT64_MAX - d) / 10u) return 0;
    v = v * 10u + d;
  }
  *out = v;
  return 1;
}
static int same(const char *a, const char *b) {
  while (*a != 0 && *a == *b) { a++; b++; }
  return *a == *b;
}

static void need(int ok) { if (!ok) die("mread: cannot map the tables in DIR (run `mochi mirror DIR`)", 0, 2); }

/* ---------------- format 2: the tables kept per landing (Mochi/Disk/RTab2.lean) ---------------- */

static struct map m_obj, m_lines, m_big, m_ekeys, m_chg, m_pairs, m_ed, m_el, m_fl, m_hk, m_files, m_fpaths, m_fino;
static const char *rdir;

static void open_r(const char *name, struct map *m) {
  static char nb[64];
  uint64_t k = 0;
  const char *p = "r/";
  while (*p) nb[k++] = *p++;
  while (*name && k + 1 < sizeof nb) nb[k++] = *name++;
  nb[k] = 0;
  need(open_map(rdir, nb, m));
}

/* Rows of a table of width w, its count checked (countOk). */
static uint64_t rows(const struct map *t, uint64_t w) { need_count(t); return rd_u64(t, 8u) / w; }

/* Bytes [o, o+n) of m, written; damaged if outside it. */
static void put_slice(const struct map *m, uint64_t o, uint64_t n) {
  if (n > m->n || o > m->n - n) damaged();
  put_bytes(m->b + o, n);
}

#define FLAG ((uint64_t)1 << 63)
#define ESC ((uint64_t)1 << 62)

/* A text cell (RTab2.cellOf): bits 0-36 the offset in the objects, 37-61 the
 * length, 63 "not UTF-8"; or, with bit 62, the row of `big` holding (offset,
 * length | bit 63). Sets *o, *n; returns the "not UTF-8" bit. */
static int span_of(uint64_t c, uint64_t *o, uint64_t *n) {
  if (c & ESC) {
    uint64_t r = c & (ESC - 1u);
    if (r >= rows(&m_big, 2u)) damaged();
    *o = cell(&m_big, 2u * r);
    uint64_t l = cell(&m_big, 2u * r + 1u);
    *n = l & ~FLAG;
    return (l & FLAG) != 0u;
  }
  *o = c & (((uint64_t)1 << 37) - 1u);
  *n = (c >> 37) & (((uint64_t)1 << 25) - 1u);
  return (c & FLAG) != 0u;
}

/* The forge's text of a line (Views.lineText): its bytes, or when they are not
 * UTF-8, each byte as the character of that code point (Latin-1), UTF-8 encoded. */
static void put_text(uint64_t c) {
  uint64_t o, n;
  if (!span_of(c, &o, &n)) { put_slice(&m_obj, o, n); return; }
  if (n > m_obj.n || o > m_obj.n - n) damaged();
  tick(n);
  for (const uint8_t *p = m_obj.b + o, *e = p + n; p < e; p++) {
    if (olen + 2u > sizeof obuf) flush_out();
    if (*p < 0x80u) obuf[olen++] = (char)*p;
    else { obuf[olen++] = (char)(0xC0u | (*p >> 6)); obuf[olen++] = (char)(0x80u | (*p & 0x3Fu)); }
  }
}

/* A line's raw bytes (show PATH). */
static void put_raw(uint64_t c) {
  uint64_t o, n;
  span_of(c, &o, &n);
  put_slice(&m_obj, o, n);
}

/* Change row k's line in `lines`: [start, end). */
static void line_of(uint64_t k, uint64_t *st, uint64_t *en) {
  *st = k == 0u ? 0u : cell(&m_chg, 5u * (k - 1u));
  *en = cell(&m_chg, 5u * k);
  if (*st > *en) damaged();
}

static int is_digits(const char *s) {
  if (*s == 0) return 0;
  for (; *s; s++) if (*s < '0' || *s > '9') return 0;
  return 1;
}
static uint64_t slen(const char *s) { uint64_t n = 0; while (s[n]) n++; return n; }

/* Compare file row r's path with p (n bytes): <0, 0, >0. */
static int path_cmp(uint64_t r, const char *p, uint64_t n) {
  uint64_t o = cell(&m_files, 8u * r), l = cell(&m_files, 8u * r + 1u);
  if (l > m_fpaths.n || o > m_fpaths.n - l) damaged();
  const uint8_t *q = m_fpaths.b + o;
  uint64_t m = l < n ? l : n, j = 0;
  while (j < m && q[j] == (uint8_t)p[j]) j++;
  if (j < m) return q[j] < (uint8_t)p[j] ? -1 : 1;
  return l < n ? -1 : (l > n ? 1 : 0);
}

/* The files row of path p, or -1. */
static int64_t file_row(const char *p) {
  uint64_t n = slen(p), lo = 0, hi = rows(&m_files, 8u);
  while (lo < hi) {
    uint64_t mid = lo + (hi - lo) / 2u;
    int c = path_cmp(mid, p, n);
    if (c == 0) return (int64_t)mid;
    if (c < 0) lo = mid + 1u; else hi = mid;
  }
  return -1;
}

/* `mochi log [-n N]`: the last N lines, newest first. */
static void cmd_log(uint64_t n) {
  open_r("chg", &m_chg); open_r("lines", &m_lines);
  uint64_t r = rows(&m_chg, 5u);
  if (r == 0u || n == 0u) { put_str("no changes\n"); return; }
  for (uint64_t i = 0; i < n && i < r; i++) {
    uint64_t st, en;
    line_of(r - 1u - i, &st, &en);
    put_slice(&m_lines, st, en - st);
  }
}

/* `mochi history P`: the changes that wrote a live file at or under P, newest first. */
#define BITS (1u << 23)
static uint64_t ino_bits[BITS / 64], chg_bits[BITS / 64];
static void cmd_history(const char *p) {
  open_r("chg", &m_chg); open_r("lines", &m_lines); open_r("pairs", &m_pairs);
  open_r("files", &m_files); open_r("fpaths", &m_fpaths);
  uint64_t n = slen(p), nf = rows(&m_files, 8u), any = 0;
  for (uint64_t r = 0; r < nf; r++) {
    uint64_t o = cell(&m_files, 8u * r), l = cell(&m_files, 8u * r + 1u), f = cell(&m_files, 8u * r + 2u);
    if (l > m_fpaths.n || o > m_fpaths.n - l) damaged();
    const uint8_t *q = m_fpaths.b + o;
    int under = n == 0u;
    if (!under && l >= n) {
      uint64_t j = 0;
      while (j < n && q[j] == (uint8_t)p[j]) j++;
      under = j == n && (l == n || q[n] == '/');
    }
    if (under) {
      if (f >= BITS) die("mread: an inode is past this reader's limit", 0, 2);
      ino_bits[f / 64u] |= (uint64_t)1 << (f % 64u);
      any = 1;
    }
  }
  uint64_t np = rows(&m_pairs, 2u), nc = rows(&m_chg, 5u), top = 0, hit = 0;
  if (any)
    for (uint64_t i = 0; i < np; i++) {
      uint64_t f = cell(&m_pairs, 2u * i), k = cell(&m_pairs, 2u * i + 1u);
      if (f < BITS && (ino_bits[f / 64u] >> (f % 64u) & 1u)) {
        if (k >= nc) damaged();
        chg_bits[k / 64u] |= (uint64_t)1 << (k % 64u);
        if (k + 1u > top) top = k + 1u;
        hit = 1;
      }
    }
  if (!hit) { put_str("no changes\n"); return; }
  for (uint64_t k = top; k-- > 0u;)
    if (chg_bits[k / 64u] >> (k % 64u) & 1u) {
      uint64_t st, en;
      line_of(k, &st, &en);
      put_slice(&m_lines, st, en - st);
    }
}

/* `mochi blame P`. */
static void cmd_blame(const char *p) {
  open_r("files", &m_files); open_r("fpaths", &m_fpaths); open_r("hk", &m_hk); open_r("fl", &m_fl);
  open_r("chg", &m_chg); open_r("lines", &m_lines); open_r("big", &m_big);
  need(open_map(rdir, "objects", &m_obj));
  int64_t r = file_row(p);
  if (r < 0) die3("error: no file ", p, " on main", 1);
  uint64_t st = cell(&m_files, 8u * (uint64_t)r + 3u), hs = cell(&m_files, 8u * (uint64_t)r + 6u),
           hn = cell(&m_files, 8u * (uint64_t)r + 7u);
  uint64_t nh = rows(&m_hk, 3u), nl = rows(&m_fl, 1u), nc = rows(&m_chg, 5u);
  if ((st & 1u) || hn == 0u) { put_str("no changes\n"); return; }
  if (hn > nh || hs > nh - hn) damaged();
  for (uint64_t h = hs; h < hs + hn; h++) {
    uint64_t l0 = cell(&m_hk, 3u * h), lc = cell(&m_hk, 3u * h + 1u), k = cell(&m_hk, 3u * h + 2u);
    if (k >= nc || lc > nl || l0 > nl - lc) damaged();
    uint64_t ls, le, pl = cell(&m_chg, 5u * k + 1u);
    line_of(k, &ls, &le);
    if (pl > le - ls) damaged();
    for (uint64_t l = l0; l < l0 + lc; l++) {
      put_slice(&m_lines, ls, pl);
      put_ch('|'); put_ch(' ');
      tick(8u);
      put_text(cell(&m_fl, l));
      put_ch('\n');
    }
  }
}

/* `mochi show PATH`: the file's bytes on main. */
static void cmd_show_file(const char *p) {
  open_r("files", &m_files); open_r("fpaths", &m_fpaths); open_r("fl", &m_fl); open_r("big", &m_big);
  need(open_map(rdir, "objects", &m_obj));
  int64_t r = file_row(p);
  if (r < 0) die3("error: no file ", p, " on main", 1);
  uint64_t st = cell(&m_files, 8u * (uint64_t)r + 3u), ls = cell(&m_files, 8u * (uint64_t)r + 4u),
           ln = cell(&m_files, 8u * (uint64_t)r + 5u), nl = rows(&m_fl, 1u);
  if (st & 2u) die3("error: ", p, " is conflicted on main", 1);
  if (ln > nl || ls > nl - ln) damaged();
  for (uint64_t l = ls; l < ls + ln; l++) {
    if (l > ls) put_ch('\n');
    tick(8u);
    put_raw(cell(&m_fl, l));
  }
}

/* `mochi show N`: a change's line and edits (CliText.changeText). */
static int miss_code = 1; /* `--miss C`: the exit code when the mirror lacks the change */
static void cmd_show_change(uint64_t id, const char *arg) {
  open_r("chg", &m_chg); open_r("lines", &m_lines); open_r("ed", &m_ed); open_r("el", &m_el);
  open_r("ekeys", &m_ekeys); open_r("big", &m_big); open_r("files", &m_files);
  open_r("fpaths", &m_fpaths); open_r("fino", &m_fino);
  need(open_map(rdir, "objects", &m_obj));
  uint64_t nc = rows(&m_chg, 5u), k = 0;
  while (k < nc && cell(&m_chg, 5u * k + 2u) != id) k++;
  if (k == nc) {
    if (miss_code != 1) { flush_out(); os_exit(miss_code); }
    die3("error: no change ", arg, " in the mirror (it holds the changes landed on main)", 1);
  }
  uint64_t ls, le, e0 = cell(&m_chg, 5u * k + 3u), en = cell(&m_chg, 5u * k + 4u);
  uint64_t ne = rows(&m_ed, 6u), nl = rows(&m_el, 1u), nf = rows(&m_files, 8u), ni = rows(&m_fino, 2u);
  line_of(k, &ls, &le);
  put_slice(&m_lines, ls, le - ls);
  if (en > ne || e0 > ne - en) damaged();
  for (uint64_t e = e0; e < e0 + en; e++) {
    uint64_t ino = cell(&m_ed, 6u * e), lo = cell(&m_ed, 6u * e + 1u), ll = cell(&m_ed, 6u * e + 2u),
             l0 = cell(&m_ed, 6u * e + 3u), nd = cell(&m_ed, 6u * e + 4u), nn = cell(&m_ed, 6u * e + 5u);
    put_str("--- ");
    int64_t fr = -1;
    if (ino > 0u) { /* the file's path on main, through fino (sorted by inode) */
      uint64_t lo2 = 0, hi2 = ni;
      while (lo2 < hi2) {
        uint64_t mid = lo2 + (hi2 - lo2) / 2u, v = cell(&m_fino, 2u * mid);
        if (v == ino - 1u) { fr = (int64_t)cell(&m_fino, 2u * mid + 1u); break; }
        if (v < ino - 1u) lo2 = mid + 1u; else hi2 = mid;
      }
    }
    if (fr >= 0) {
      if ((uint64_t)fr >= nf) damaged();
      put_slice(&m_fpaths, cell(&m_files, 8u * (uint64_t)fr), cell(&m_files, 8u * (uint64_t)fr + 1u));
    } else put_slice(&m_ekeys, lo, ll);
    put_ch('\n');
    if (nd > nl || nn > nl - nd || l0 > nl - nd - nn) damaged();
    for (uint64_t l = l0; l < l0 + nd + nn; l++) {
      put_ch(l < l0 + nd ? '-' : '+');
      tick(8u);
      put_text(cell(&m_el, l));
      put_ch('\n');
    }
  }
}

static int run(int argc, char **argv) {
  if (argc < 3) die("usage: mread log DIR [-n N] | history|blame DIR PATH | show DIR N|PATH | lookup|deps DIR ID | order|dump DIR", 0, 2);
  const char *cmd = argv[1], *dir = argv[2];
  rdir = dir;
  if (same(cmd, "log")) {
    uint64_t n = 20;
    if (argc == 5 && same(argv[3], "-n")) { if (!parse_u64(argv[4], &n)) die("mread: N must be a number", 0, 2); }
    else if (argc != 3) die("usage: mread log DIR [-n N]", 0, 2);
    cmd_log(n);
  } else if (same(cmd, "history") || same(cmd, "blame") || same(cmd, "show")) {
    if (argc == 6 && same(cmd, "show") && same(argv[4], "--miss")) {
      uint64_t c;
      if (!parse_u64(argv[5], &c) || c > 125u) die("mread: --miss takes an exit code", 0, 2);
      miss_code = (int)c;
      argc = 4;
    }
    if (argc != 4) die("usage: mread history|blame DIR PATH | show DIR N|PATH [--miss C]", 0, 2);
    const char *p = argv[3];
    if (same(cmd, "history")) cmd_history(p);
    else if (same(cmd, "blame")) cmd_blame(p);
    else if (p[0] == '.' && p[1] == '/') cmd_show_file(p + 2);
    else if (is_digits(p)) {
      uint64_t id;
      if (!parse_u64(p, &id)) die("mread: N must be a number", 0, 2);
      cmd_show_change(id, p);
    } else cmd_show_file(p);
  } else {
    struct map ix, dx, ex;
    need(open_map(dir, "tabs/changes", &ix) && open_map(dir, "tabs/spans", &dx) && open_map(dir, "tabs/deps", &ex));
    if (same(cmd, "lookup") || same(cmd, "deps")) {
      uint64_t id;
      if (argc != 4 || !parse_u64(argv[3], &id)) die("mread: ID must be a number", 0, 2);
      if (same(cmd, "lookup")) {
        struct opt2 p = lookup(&ix, id);
        if (p.some) { put_u64(p.a); put_ch(' '); put_u64(p.b); put_ch('\n'); } else put_str("none\n");
      } else { put_deps(&dx, &ex, id, '\n'); put_ch('\n'); }
    } else if (same(cmd, "order") || same(cmd, "dump")) {
      need_count(&ix); /* orderMG */
      uint64_t nr = rd_u64(&ix, 8u) / 3u;
      int dump = same(cmd, "dump");
      for (uint64_t k = 0; k < nr; k++) {
        uint64_t id = cell(&ix, 3u * k);
        put_u64(id);
        if (dump) {
          struct opt2 p = lookup(&ix, id);
          put_ch(' ');
          if (p.some) { put_u64(p.a); put_ch(' '); put_u64(p.b); } else put_str("none");
          put_str(": ");
          put_deps(&dx, &ex, id, ' ');
        }
        put_ch('\n');
      }
    } else die("mread: unknown command ", cmd, 2);
  }
  flush_out();
  return 0;
}

#ifdef MREAD_NOLIBC
/* gcc may emit these for copies; a byte loop is enough here. */
void *memcpy(void *d, const void *s, size_t n) {
  uint8_t *a = d; const uint8_t *b = s;
  for (size_t i = 0; i < n; i++) a[i] = b[i];
  return d;
}
void *memset(void *d, int c, size_t n) {
  uint8_t *a = d;
  for (size_t i = 0; i < n; i++) a[i] = (uint8_t)c;
  return d;
}
__attribute__((used)) void cstart(long *sp) {
  int argc = (int)sp[0];
  char **argv = (char **)(sp + 1);
  os_exit(run(argc, argv));
}
#if defined(__x86_64__)
__asm__(".global _start\n_start:\n  xor %rbp,%rbp\n  mov %rsp,%rdi\n  and $-16,%rsp\n  call cstart\n  hlt\n");
#else
__asm__(".global _start\n_start:\n  mov x0, sp\n  and sp, x0, #-16\n  bl cstart\n");
#endif
#else
int main(int argc, char **argv) { return run(argc, argv); }
#endif

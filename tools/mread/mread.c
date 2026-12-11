/*
 * mread: Mochi's local reader (C27-T-D1, option A). Reads a `mochi mirror`
 * copy's tables in place, through read-only mappings, and writes answers
 * straight from the mapping: no heap, no parsing beyond the mapped offsets.
 *
 * Proved against the Lean reads by Kraken (C27-T-K). Each function names the
 * Lean definition it mirrors; Lean `Nat` arithmetic is kept exact by explicit
 * bounds checks. Where speed and one-to-one mirroring differ it says so
 * (rt_find: binary search where the Lean read `rtFind` scans the same sorted
 * rows).
 *
 * Build without libc (Linux x86-64 or AArch64; raw syscalls, tiny static
 * binary; openat, fstat, mmap, madvise, write, exit_group):
 *            cc -O2 -DMREAD_NOLIBC -nostdlib -static -fno-builtin
 *            -fno-stack-protector -o mread mread.c
 * or with libc (tests, ASan, macOS):  cc -O2 -o mread mread.c
 *
 *   mread log DIR [-n N]       `mochi log [-n N]` (default 20)
 *   mread history DIR PATH     `mochi history PATH`
 *   mread blame DIR PATH       `mochi blame PATH`
 *   mread show DIR PATH        the file's lines at the head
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
/* Bytes of a mapping: straight from it (large values skip the buffer). */
static void put_bytes(const uint8_t *b, uint64_t n) {
  if (n >= sizeof obuf / 2) { flush_out(); write_all(1, b, n); return; }
  for (uint64_t i = 0; i < n; i++) put_ch((char)b[i]);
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

/* ---------------- the rendered tables ---------------- */

/* rtFind t b k (RTab.lean) over rows sorted by key bytes: binary search (the
 * Lean read scans; equal on sorted rows with distinct keys, C27-T-K). */
static struct opt2 rt_find(const struct map *t, const struct map *b, const uint8_t *k, uint64_t kn) {
  struct opt2 r = {0, 0, 0};
  need_count(t);
  uint64_t lo = 0, hi = rd_u64(t, 8u) / 4u;
  while (lo < hi) {
    uint64_t mid = lo + (hi - lo) / 2u;
    uint64_t ko = cell(t, 4u * mid), kl = cell(t, 4u * mid + 1u);
    if (kl > b->n || ko > b->n - kl) damaged();
    const uint8_t *p = b->b + ko;
    uint64_t n = kl < kn ? kl : kn, j = 0;
    while (j < n && p[j] == k[j]) j++;
    int c = j < n ? (p[j] < k[j] ? -1 : 1) : (kl < kn ? -1 : (kl > kn ? 1 : 0));
    if (c == 0) {
      r.some = 1; r.a = cell(t, 4u * mid + 2u); r.b = cell(t, 4u * mid + 3u);
      if (r.b > b->n || r.a > b->n - r.b) damaged();
      return r;
    }
    if (c < 0) lo = mid + 1u; else hi = mid;
  }
  return r;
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

/* "PREFIX/PATH" as the key bytes. */
static uint8_t kbuf[4096];
static uint64_t make_key(const char *prefix, const char *path) {
  uint64_t k = 0;
  for (; *prefix != 0; prefix++) kbuf[k++] = (uint8_t)*prefix;
  for (; *path != 0; path++) { if (k + 1u >= sizeof kbuf) die("mread: path too long", 0, 2); kbuf[k++] = (uint8_t)*path; }
  return k;
}

static void need(int ok) { if (!ok) die("mread: cannot map the tables in DIR (run `mochi mirror DIR`)", 0, 2); }

static int run(int argc, char **argv) {
  if (argc < 3) die("usage: mread log DIR [-n N] | history|blame|show DIR PATH | lookup|deps DIR ID | order|dump DIR", 0, 2);
  const char *cmd = argv[1], *dir = argv[2];
  if (same(cmd, "log") || same(cmd, "history") || same(cmd, "blame") || same(cmd, "show")) {
    struct map t, b;
    need(open_map(dir, "rt", &t) && open_map(dir, "rt.blob", &b));
    if (same(cmd, "log")) {
      uint64_t n = 20;
      if (argc == 5 && same(argv[3], "-n")) { if (!parse_u64(argv[4], &n)) die("mread: N must be a number", 0, 2); }
      else if (argc != 3) die("usage: mread log DIR [-n N]", 0, 2);
      struct map e;
      need(open_map(dir, "logends", &e));
      need_count(&e);
      struct opt2 v = rt_find(&t, &b, (const uint8_t *)"log", 3u);
      uint64_t lines = rd_u64(&e, 8u), len = 0;
      if (v.some && n > 0u && lines > 0u) len = cell(&e, (n < lines ? n : lines) - 1u);
      if (!v.some || len > v.b) damaged();
      if (len == 0u) put_str("no changes\n"); else put_bytes(b.b + v.a, len);
    } else {
      if (argc != 4) die("usage: mread history|blame|show DIR PATH", 0, 2);
      const char *pre = same(cmd, "history") ? "history/" : same(cmd, "blame") ? "blame/" : "show/";
      uint64_t kn = make_key(pre, argv[3]);
      struct opt2 v = rt_find(&t, &b, kbuf, kn);
      if (!v.some) {
        if (same(cmd, "history")) put_str("no changes\n");
        else die3("error: no file ", argv[3], " on main", 1);
      } else if (v.b == 0u && !same(cmd, "show")) put_str("no changes\n");
      else put_bytes(b.b + v.a, v.b);
    }
  } else {
    struct map ix, dx, ex;
    need(open_map(dir, "changes", &ix) && open_map(dir, "spans", &dx) && open_map(dir, "deps", &ex));
    if (same(cmd, "lookup") || same(cmd, "deps")) {
      uint64_t id;
      if (argc != 4 || !parse_u64(argv[3], &id)) die("mread: ID must be a number", 0, 2);
      if (same(cmd, "lookup")) {
        struct opt2 p = lookup(&ix, id);
        if (p.some) { put_u64(p.a); put_ch(' '); put_u64(p.b); put_ch('\n'); } else put_str("none\n");
      } else { put_deps(&dx, &ex, id, '\n'); put_ch('\n'); }
    } else if (same(cmd, "order") || same(cmd, "dump")) {
      need_count(&ix); /* orderMG */
      uint64_t rows = rd_u64(&ix, 8u) / 3u;
      int dump = same(cmd, "dump");
      for (uint64_t k = 0; k < rows; k++) {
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

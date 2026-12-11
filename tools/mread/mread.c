/*
 * mread: Mochi's local reader (C27-T-D1, option A). Reads a `mochi mirror`
 * copy's tables in place, through read-only mappings.
 *
 * Written to be proved against the Lean reads by Kraken (C27-T-K): each
 * function below mirrors one Lean definition one-to-one (named in its
 * comment), with the Lean `Nat` arithmetic kept exact by explicit bounds
 * checks (every value read is below 2^64, and every index the Lean code
 * forms from a table of `rows` rows stays below 2^64 for rows < 2^62).
 * No libc beyond open, fstat, mmap, write and _exit; no varargs; fixed-size
 * buffers.
 *
 *   mread lookup DIR ID   pos and length of change ID's payload  (lookupM)
 *   mread deps DIR ID     its dependencies, one per line          (depsAtM)
 *   mread order DIR       the store order, one id per line        (orderM)
 *   mread dump DIR        for each id in order: "id pos len: deps" (the
 *                         differential test's form, = mmapcheck dumpreads)
 *
 * DIR is the tables directory (`DIR/changes`, `DIR/spans`, `DIR/deps`).
 */
#include <stdint.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

/* A read-only mapping: `b` holds `n` bytes (`Mmap.model`). */
struct map {
  const uint8_t *b;
  uint64_t n;
};

/* tabMagic, tabMagicS (Mochi/Disk/IxFmt.lean, IxSearch.lean). */
#define TAB_MAGIC ((uint64_t)0x315458494843ULL * 256u * 256u + 0x4f4du)
#define TAB_MAGIC_S (TAB_MAGIC + 1u)

/* rdU64 B i: the little-endian u64 at i, 0 when [i, i+8) is not inside. */
static uint64_t rd_u64(const struct map *m, uint64_t i) {
  if (m->n < 8u || i > m->n - 8u) return 0;
  uint64_t v = 0;
  for (int k = 7; k >= 0; k--) v = v * 256u + m->b[i + (uint64_t)k];
  return v;
}

/* cellM m c = rdU64 m (16 + 8 * c). */
static uint64_t cell(const struct map *m, uint64_t c) {
  if (c > (UINT64_MAX - 16u) / 8u) return 0; /* 16 + 8c is past any file */
  return rd_u64(m, 16u + 8u * c);
}

/* An `Option (Nat × Nat)`. */
struct opt2 {
  int some;
  uint64_t a;
  uint64_t b;
};

/* scanIx (cellM m) i k fuel. */
static struct opt2 scan_ix(const struct map *m, uint64_t i, uint64_t k, uint64_t fuel) {
  struct opt2 r = {0, 0, 0};
  while (fuel > 0u) {
    if (cell(m, 3u * k) == i) {
      r.some = 1;
      r.a = cell(m, 3u * k + 1u);
      r.b = cell(m, 3u * k + 2u);
      return r;
    }
    k = k + 1u;
    fuel = fuel - 1u;
  }
  return r;
}

/* bsearch (cellM m) i lo hi fuel. */
static struct opt2 bsearch_ix(const struct map *m, uint64_t i, uint64_t lo, uint64_t hi, uint64_t fuel) {
  struct opt2 r = {0, 0, 0};
  while (fuel > 0u) {
    fuel = fuel - 1u;
    if (!(lo < hi)) return r;
    uint64_t mid = (lo + hi) / 2u;
    uint64_t v = cell(m, 3u * mid);
    if (v == i) {
      r.some = 1;
      r.a = cell(m, 3u * mid + 1u);
      r.b = cell(m, 3u * mid + 2u);
      return r;
    }
    if (v < i) lo = mid + 1u;
    else hi = mid;
  }
  return r;
}

/* rows: xm.u64 8 / 3. */
static uint64_t rows_of(const struct map *m) { return rd_u64(m, 8u) / 3u; }

/* lookupM xm i. */
static struct opt2 lookup(const struct map *m, uint64_t i) {
  uint64_t rows = rows_of(m);
  if (rd_u64(m, 0u) == TAB_MAGIC_S) return bsearch_ix(m, i, 0u, rows, rows + 1u);
  return scan_ix(m, i, 0u, rows);
}

/* ---- output: no stdio ---- */

static char obuf[65536];
static uint64_t olen = 0;

static void flush_out(void) {
  uint64_t off = 0;
  while (off < olen) {
    ssize_t w = write(1, obuf + off, (size_t)(olen - off));
    if (w <= 0) _exit(3);
    off += (uint64_t)w;
  }
  olen = 0;
}

static void put_ch(char c) {
  if (olen == sizeof obuf) flush_out();
  obuf[olen] = c;
  olen = olen + 1u;
}

static void put_str(const char *s) {
  while (*s != 0) {
    put_ch(*s);
    s = s + 1;
  }
}

static void put_u64(uint64_t v) {
  char d[20];
  int k = 0;
  do {
    d[k] = (char)('0' + (int)(v % 10u));
    v = v / 10u;
    k = k + 1;
  } while (v != 0u);
  while (k > 0) {
    k = k - 1;
    put_ch(d[k]);
  }
}

/* readSpan ex s n: cells s .. s+n-1 (each on its own after `sep`). */
static void put_span(const struct map *ex, uint64_t s, uint64_t n, char sep) {
  for (uint64_t j = 0; j < n; j++) {
    if (s > UINT64_MAX - j) put_u64(0); /* s + j past any file */
    else put_u64(cell(ex, s + j));
    if (j + 1u < n) put_ch(sep);
  }
}

/* depsAtM dx ex i. */
static void put_deps(const struct map *dx, const struct map *ex, uint64_t i, char sep) {
  struct opt2 p = lookup(dx, i);
  if (p.some) put_span(ex, p.a, p.b, sep);
}

/* ---- files ---- */

static int parse_u64(const char *s, uint64_t *out) {
  uint64_t v = 0;
  if (*s == 0) return 0;
  while (*s != 0) {
    if (*s < '0' || *s > '9') return 0;
    uint64_t d = (uint64_t)(*s - '0');
    if (v > (UINT64_MAX - d) / 10u) return 0;
    v = v * 10u + d;
    s = s + 1;
  }
  *out = v;
  return 1;
}

static char pbuf[4096];

/* DIR "/" NAME into pbuf; 0 if it does not fit. */
static int join(const char *dir, const char *name) {
  uint64_t k = 0;
  while (*dir != 0) {
    if (k + 1u >= sizeof pbuf) return 0;
    pbuf[k] = *dir; k = k + 1u; dir = dir + 1;
  }
  if (k + 1u >= sizeof pbuf) return 0;
  pbuf[k] = '/'; k = k + 1u;
  while (*name != 0) {
    if (k + 1u >= sizeof pbuf) return 0;
    pbuf[k] = *name; k = k + 1u; name = name + 1;
  }
  pbuf[k] = 0;
  return 1;
}

static const uint8_t empty_file[1] = {0};

/* Map DIR/NAME read-only; an empty file maps to no bytes. */
static int open_map(const char *dir, const char *name, struct map *m) {
  if (!join(dir, name)) return 0;
  int fd = open(pbuf, O_RDONLY);
  if (fd < 0) return 0;
  struct stat st;
  if (fstat(fd, &st) != 0) return 0;
  m->n = (uint64_t)st.st_size;
  if (m->n == 0u) { m->b = empty_file; return 1; }
  void *p = mmap(0, (size_t)m->n, PROT_READ, MAP_PRIVATE, fd, 0);
  if (p == MAP_FAILED) return 0;
  m->b = (const uint8_t *)p;
  return 1;
}

static void fail(const char *msg) {
  olen = 0;
  put_str("mread: ");
  put_str(msg);
  put_ch('\n');
  uint64_t off = 0;
  while (off < olen) {
    ssize_t w = write(2, obuf + off, (size_t)(olen - off));
    if (w <= 0) break;
    off += (uint64_t)w;
  }
  _exit(2);
}

static int same(const char *a, const char *b) {
  while (*a != 0 && *a == *b) { a = a + 1; b = b + 1; }
  return *a == *b;
}

int main(int argc, char **argv) {
  struct map ix, dx, ex;
  if (argc < 3) fail("usage: mread lookup|deps DIR ID | order|dump DIR");
  if (!open_map(argv[2], "changes", &ix) || !open_map(argv[2], "spans", &dx) || !open_map(argv[2], "deps", &ex))
    fail("cannot map the tables (DIR/changes, DIR/spans, DIR/deps)");
  const char *cmd = argv[1];
  if (same(cmd, "lookup") || same(cmd, "deps")) {
    uint64_t id;
    if (argc != 4 || !parse_u64(argv[3], &id)) fail("ID must be a number");
    if (same(cmd, "lookup")) {
      struct opt2 p = lookup(&ix, id);
      if (p.some) { put_u64(p.a); put_ch(' '); put_u64(p.b); put_ch('\n'); }
      else put_str("none\n");
    } else {
      put_deps(&dx, &ex, id, '\n');
      put_ch('\n');
    }
  } else if (same(cmd, "order") || same(cmd, "dump")) {
    uint64_t rows = rows_of(&ix);
    int dump = same(cmd, "dump");
    for (uint64_t k = 0; k < rows; k++) {
      uint64_t id = cell(&ix, 3u * k); /* orderM */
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
  } else fail("unknown command");
  flush_out();
  _exit(0);
}

/* C27-T-M2-R1 measurement only (no mochi format uses it): LZ4 block format, independent blocks.
 *   lz4b pack BLOB BS DEPTH OUT       compress BLOB in blocks of BS bytes; OUT.z, OUT.ix
 *   lz4b read OUT BS SPANS            print each span (u64 off, u64 len) of the blob,
 *                                     decompressing only the blocks it touches (no heap)
 *   lz4b raw BLOB SPANS               the same from the uncompressed blob, mapped
 * (pack checks that every block decompresses to its bytes; -DSLOTS=N: blocks cached by read)
 * Measurements for board C27-T-M2-R1; not part of mochi.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <time.h>

#define MAXB 65536
static const uint8_t *map(const char *p, uint64_t *n) {
  int fd = open(p, O_RDONLY); struct stat st;
  if (fd < 0 || fstat(fd, &st) != 0) { perror(p); exit(2); }
  *n = (uint64_t)st.st_size;
  if (*n == 0) return (const uint8_t *)"";
  void *m = mmap(0, *n, PROT_READ, MAP_PRIVATE, fd, 0);
  if (m == MAP_FAILED) { perror("mmap"); exit(2); }
#ifdef MADV_NOHUGEPAGE
  madvise(m, *n, MADV_NOHUGEPAGE);
#endif
  return m;
}
static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

/* ---- compressor: greedy, hash chains of DEPTH candidates ---- */
static int head[1 << 16], prevp[MAXB];
static int lz4c(const uint8_t *s, int n, uint8_t *d, int depth) {
  int ip = 0, anchor = 0, op = 0, mflimit = n - 12, mlimit = n - 5;
  for (int i = 0; i < (1 << 16); i++) head[i] = -1;
  while (ip < mflimit) {
    uint32_t h = (rd32(s + ip) * 2654435761u) >> 16;
    int best = 0, boff = 0, c = head[h], k = 0;
    while (c >= 0 && k < depth && ip - c <= 65535) {
      if (rd32(s + c) == rd32(s + ip)) {
        int l = 4; while (ip + l < mlimit && s[c + l] == s[ip + l]) l++;
        if (l > best) { best = l; boff = ip - c; }
      }
      c = prevp[c]; k++;
    }
    prevp[ip] = head[h]; head[h] = ip;
    if (best < 4) { ip++; continue; }
    int lit = ip - anchor, ml = best - 4;
    uint8_t *tok = d + op++;
    *tok = (uint8_t)((lit >= 15 ? 15 : lit) << 4 | (ml >= 15 ? 15 : ml));
    if (lit >= 15) { int r = lit - 15; while (r >= 255) { d[op++] = 255; r -= 255; } d[op++] = (uint8_t)r; }
    memcpy(d + op, s + anchor, lit); op += lit;
    d[op++] = (uint8_t)boff; d[op++] = (uint8_t)(boff >> 8);
    if (ml >= 15) { int r = ml - 15; while (r >= 255) { d[op++] = 255; r -= 255; } d[op++] = (uint8_t)r; }
    for (int p = ip + 1; p < ip + best && p < mflimit; p++) {
      uint32_t h2 = (rd32(s + p) * 2654435761u) >> 16; prevp[p] = head[h2]; head[h2] = p;
    }
    ip += best; anchor = ip;
  }
  int lit = n - anchor;
  d[op++] = (uint8_t)((lit >= 15 ? 15 : lit) << 4);
  if (lit >= 15) { int r = lit - 15; while (r >= 255) { d[op++] = 255; r -= 255; } d[op++] = (uint8_t)r; }
  memcpy(d + op, s + anchor, lit); op += lit;
  return op;
}

/* ---- decompressor: the part a reader carries (bounds-checked, no heap) ---- */
static int lz4d(const uint8_t *s, int sn, uint8_t *d, int cap) {
  int ip = 0, op = 0;
  for (;;) {
    if (ip >= sn) return -1;
    int tok = s[ip++], lit = tok >> 4;
    if (lit == 15) { int b; do { if (ip >= sn) return -1; b = s[ip++]; lit += b; } while (b == 255); }
    if (lit > sn - ip || lit > cap - op) return -1;
    for (int i = 0; i < lit; i++) d[op + i] = s[ip + i];
    ip += lit; op += lit;
    if (ip == sn) return op;
    if (ip + 2 > sn) return -1;
    int off = s[ip] | s[ip + 1] << 8; ip += 2;
    if (off == 0 || off > op) return -1;
    int ml = (tok & 15) + 4;
    if ((tok & 15) == 15) { int b; do { if (ip >= sn) return -1; b = s[ip++]; ml += b; } while (b == 255); }
    if (ml > cap - op) return -1;
    for (int i = 0; i < ml; i++) d[op + i] = d[op - off + i];
    op += ml;
  }
}

static uint8_t inb[MAXB], outb[MAXB + MAXB / 255 + 64];
#ifndef SLOTS
#define SLOTS 2
#endif
static uint8_t cache[SLOTS][MAXB]; static int64_t cblk[SLOTS]; static int clen[SLOTS]; static uint64_t cuse[SLOTS], tickc = 0;
static char obuf[1 << 16]; static size_t olen = 0;
static void flush(void) { if (olen && write(1, obuf, olen) < 0) exit(3); olen = 0; }
static void out(const uint8_t *b, size_t n) {
  while (n) { if (olen == sizeof obuf) flush(); size_t k = sizeof obuf - olen; if (k > n) k = n; memcpy(obuf + olen, b, k); olen += k; b += k; n -= k; }
}

int main(int argc, char **argv) {
  if (argc == 6 && !strcmp(argv[1], "pack")) {
    uint64_t n; const uint8_t *b = map(argv[2], &n);
    int bs = atoi(argv[3]), depth = atoi(argv[4]);
    char p[4096]; snprintf(p, sizeof p, "%s.z", argv[5]); FILE *z = fopen(p, "wb");
    snprintf(p, sizeof p, "%s.ix", argv[5]); FILE *ix = fopen(p, "wb");
    uint64_t pos = 0; struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t o = 0; o < n; o += (uint64_t)bs) {
      int k = (int)(n - o < (uint64_t)bs ? n - o : (uint64_t)bs);
      memcpy(inb, b + o, k);
      int c = lz4c(inb, k, outb, depth);
      int chk = lz4d(outb, c, cache[0], MAXB);
      if (chk != k || memcmp(cache[0], inb, k)) { fprintf(stderr, "round trip failed at %llu\n", (unsigned long long)o); return 1; }
      fwrite(&pos, 8, 1, ix); fwrite(outb, 1, c, z); pos += (uint64_t)c;
    }
    fwrite(&pos, 8, 1, ix); fclose(z); fclose(ix);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    printf("blocks %d B depth %d: %llu -> %llu bytes (%.1f%%), %.2f s\n", bs, depth, (unsigned long long)n,
           (unsigned long long)pos, 100.0 * pos / n, (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) / 1e9);
    return 0;
  }
  for (int q = 0; q < SLOTS; q++) cblk[q] = -1;
  if (argc == 5 && !strcmp(argv[1], "read")) {
    char p[4096]; uint64_t zn, xn, sn;
    snprintf(p, sizeof p, "%s.z", argv[2]); const uint8_t *z = map(p, &zn);
    snprintf(p, sizeof p, "%s.ix", argv[2]); const uint8_t *ix = map(p, &xn);
    uint64_t bs = (uint64_t)atoi(argv[3]); const uint64_t *sp = (const uint64_t *)map(argv[4], &sn);
    uint64_t nb = xn / 8 - 1, blocks = 0;
    for (uint64_t i = 0; i + 1 < sn / 8; i += 2) {
      uint64_t o = sp[i], n = sp[i + 1];
      while (n) {
        uint64_t b = o / bs, w = o % bs;
        if (b >= nb) return 4;
        int s = -1;
        for (int q = 0; q < SLOTS; q++) if (cblk[q] == (int64_t)b) { s = q; break; }
        if (s < 0) {
          s = 0;
          for (int q = 1; q < SLOTS; q++) if (cuse[q] < cuse[s]) s = q; /* least recently used */
          uint64_t a = ((const uint64_t *)ix)[b], e = ((const uint64_t *)ix)[b + 1];
          if (e < a || e > zn) return 4;
          clen[s] = lz4d(z + a, (int)(e - a), cache[s], MAXB); cblk[s] = (int64_t)b; blocks++;
          if (clen[s] < 0) return 4;
        }
        cuse[s] = ++tickc;
        uint64_t k = (uint64_t)clen[s] - w; if (k > n) k = n;
        out(cache[s] + w, k); o += k; n -= k;
      }
      out((const uint8_t *)"\n", 1);
    }
    flush(); fprintf(stderr, "blocks decompressed: %llu\n", (unsigned long long)blocks);
    return 0;
  }
  if (argc == 4 && !strcmp(argv[1], "raw")) {
    uint64_t bn, sn; const uint8_t *b = map(argv[2], &bn); const uint64_t *sp = (const uint64_t *)map(argv[3], &sn);
    for (uint64_t i = 0; i + 1 < sn / 8; i += 2) { if (sp[i] + sp[i + 1] > bn) return 4; out(b + sp[i], sp[i + 1]); out((const uint8_t *)"\n", 1); }
    flush(); return 0;
  }
  fprintf(stderr, "usage: see the header\n");
  return 2;
}

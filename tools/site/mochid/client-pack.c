/* Emit an M1 pack. Each 16 KiB page is a little-endian offset and the
 * differences from the previous client at that offset. UINT32_MAX selects
 * zeroes, including for a fresh installation. Matching only saves space:
 * the receiver verifies the complete reconstructed executable. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { PAGE = 16384, TABLE = 1 << 23 };
static uint32_t positions[TABLE];
static unsigned char *read_file(const char *path, size_t *size) {
  FILE *f = fopen(path, "rb");
  if (!f || fseek(f, 0, SEEK_END)) return NULL;
  long n = ftell(f);
  if (n <= 0 || n > 512L * 1024 * 1024 || fseek(f, 0, SEEK_SET)) return NULL;
  unsigned char *p = malloc(n);
  if (!p || fread(p, 1, n, f) != (size_t)n || fclose(f)) return NULL;
  *size = n;
  return p;
}

static unsigned slot(const unsigned char *p) {
  uint64_t word;
  memcpy(&word, p, sizeof word);
  return (word * UINT64_C(11400714819323198485)) >> 41;
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 3) return 2;
  size_t n, m = 0;
  unsigned char *target = read_file(argv[1], &n);
  unsigned char *base = argc == 3 ? read_file(argv[2], &m) : NULL;
  if (!target || (argc == 3 && !base)) return 1;
  for (size_t i = 0; i + 8 <= m; i += 16) positions[slot(base+i)] = i+1;
  size_t next = 0;
  for (size_t i = 0; i < n; i += PAGE) {
    size_t len = n-i < PAGE ? n-i : PAGE;
    uint32_t off = UINT32_MAX;
    unsigned best = 0;
    /* Try the preceding alignment, then anchors across the page. */
    for (size_t j = 0; base && j + 8 <= len; j += 127) {
      size_t k = next;
      if (j) {
        size_t pos = positions[slot(target+i+j)];
        if (pos <= j) continue;
        k = pos-1-j;
      }
      if (k + len > m || k == off) continue;
      unsigned score = 0;
      for (size_t a = 0; a < len; a += 61) score += target[i+a] == base[k+a];
      if (score > best) { best = score; off = k; }
      if (best * 61 >= len) break;
    }
    for (int shift = 0; shift < 32; shift += 8) putchar((off >> shift) & 255);
    if (off != UINT32_MAX) {
      next = off + len;
      for (size_t j = 0; j < len; j++) target[i+j] -= base[off+j];
    }
    if (fwrite(target+i, 1, len, stdout) != len) return 1;
  }
  return fflush(stdout) || ferror(stdout);
}

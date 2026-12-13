/* Exercise the real C/OS cap sampler across fork and private COW growth. */
#include "../../spec/c/mochid_fork.c"
#include <sys/mman.h>
int main(void) {
  const size_t n = 64UL << 20;
  unsigned char *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) return 10;
  for (size_t i = 0; i < n; i += 4096) p[i] = 1;
  int go[2], done[2]; if (pipe(go) || pipe(done)) return 11;
  pid_t kid = fork(); if (kid < 0) return 12;
  if (kid == 0) {
    close(go[1]); close(done[0]); char b;
    if (read(go[0], &b, 1) != 1) _exit(13);
    for (size_t i = 0; i < n; i += 4096) p[i] = 2;
    if (write(done[1], "x", 1) != 1) _exit(14);
    if (read(go[0], &b, 1) != 1) _exit(15);
    _exit(0);
  }
  close(go[0]); close(done[1]);
  uint64_t before = private_rss(kid);
  if (write(go[1], "x", 1) != 1) return 16;
  char b; if (read(done[0], &b, 1) != 1) return 17;
  uint64_t after = private_rss(kid);
  if (write(go[1], "x", 1) != 1) return 18;
  int status; reap(kid, &status);
  printf("{\"private_before_bytes\": %llu, \"private_after_bytes\": %llu, \"cow_bytes\": %zu}\n", (unsigned long long)before, (unsigned long long)after, n);
  return !(before > 0 && before < (4UL << 20) && after >= n && after > before + (60UL << 20) && WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

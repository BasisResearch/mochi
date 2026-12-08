/* Test shim for tools/remote/eintr_test.sh: interrupted system calls in mochi's
   store layer. Loaded with DYLD_INSERT_LIBRARIES (macOS) or LD_PRELOAD (Linux).
   EINTR_RATE=P   each call on a `.mochi` path or descriptor (open, fopen, flock,
                  read, write, fsync, fcntl, truncate, rename, unlink, mkdir, stat,
                  lstat) fails with EINTR with probability P% before doing anything,
                  as a call interrupted by a signal does; a write of more than one
                  byte may also write only part (a partial write, as after a signal).
   EINTR_SIGNAL=US  a real SIGALRM every US microseconds, handled without SA_RESTART,
                  so blocking calls (flock waiting for the lock) really fail with EINTR.
   EINTR_LOG=FILE   counts of injected EINTRs and partial writes, appended at exit. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

static int rate = -1;
static unsigned seed = 1;
static char tracked[65536];
static long injected, partial, signals;

static void init(void) {
  if (rate >= 0) return;
  const char *r = getenv("EINTR_RATE");
  rate = r ? atoi(r) : 0;
  const char *s = getenv("EINTR_SEED");
  seed = s ? (unsigned)atoi(s) : (unsigned)getpid();
}
static int mochi_path(const char *p) { return p && strstr(p, ".mochi") != NULL; }
static int coin(int pct) { init(); return pct > 0 && (int)(rand_r(&seed) % 100) < pct; }
static int intr(void) { if (coin(rate)) { injected++; errno = EINTR; return 1; } return 0; }
static int fd_tracked(int fd) { return fd >= 0 && fd < 65536 && tracked[fd]; }
static void track(int fd, const char *p) { if (fd >= 0 && fd < 65536) tracked[fd] = mochi_path(p); }

static void on_alarm(int s) { (void)s; signals++; }
static void report(void) {
  const char *f = getenv("EINTR_LOG");
  if (!f) return;
  FILE *o = fopen(f, "a");
  if (o) { fprintf(o, "%d injected=%ld partial=%ld signals=%ld\n", getpid(), injected, partial, signals); fclose(o); }
}
__attribute__((constructor)) static void start(void) {
  init();
  atexit(report);
  const char *us = getenv("EINTR_SIGNAL");
  if (us && atoi(us) > 0) {
    struct sigaction sa; memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_alarm; sa.sa_flags = 0;   /* no SA_RESTART: blocking calls fail with EINTR */
    sigaction(SIGALRM, &sa, NULL);
    struct itimerval it = {{0, atoi(us)}, {0, atoi(us)}};
    setitimer(ITIMER_REAL, &it, NULL);
  }
}

#ifdef __APPLE__
#define REAL(f) f
#define WRAP(f) my_##f
#define INTERPOSE(f) \
  __attribute__((used)) static struct { const void *n, *o; } interpose_##f \
  __attribute__((section("__DATA,__interpose"))) = {(const void *)my_##f, (const void *)f};
#else
#define REAL(f) ((__typeof__(&f))dlsym(RTLD_NEXT, #f))
#define WRAP(f) f
#define INTERPOSE(f)
#endif

int WRAP(open)(const char *p, int fl, ...) {
  va_list a; va_start(a, fl); int m = (fl & O_CREAT) ? va_arg(a, int) : 0; va_end(a);
  if (mochi_path(p) && intr()) return -1;
  int fd = REAL(open)(p, fl, m); track(fd, p); return fd;
}
INTERPOSE(open)
FILE *WRAP(fopen)(const char *p, const char *m) {
  if (mochi_path(p) && intr()) return NULL;
  FILE *f = REAL(fopen)(p, m); if (f) track(fileno(f), p); return f;
}
INTERPOSE(fopen)
int WRAP(close)(int fd) { if (fd >= 0 && fd < 65536) tracked[fd] = 0; return REAL(close)(fd); }
INTERPOSE(close)
int WRAP(flock)(int fd, int op) { if (fd_tracked(fd) && intr()) return -1; return REAL(flock)(fd, op); }
INTERPOSE(flock)
ssize_t WRAP(read)(int fd, void *b, size_t n) { if (fd_tracked(fd) && intr()) return -1; return REAL(read)(fd, b, n); }
INTERPOSE(read)
ssize_t WRAP(write)(int fd, const void *b, size_t n) {
  if (fd_tracked(fd)) {
    if (intr()) return -1;
    if (n > 1 && coin(rate)) { partial++; return REAL(write)(fd, b, n / 2); }
  }
  return REAL(write)(fd, b, n);
}
INTERPOSE(write)
int WRAP(fsync)(int fd) { if (fd_tracked(fd) && intr()) return -1; return REAL(fsync)(fd); }
INTERPOSE(fsync)
int WRAP(fcntl)(int fd, int cmd, ...) {
  va_list a; va_start(a, cmd); void *arg = va_arg(a, void *); va_end(a);
  if (fd_tracked(fd) && intr()) return -1;
  return REAL(fcntl)(fd, cmd, arg);
}
INTERPOSE(fcntl)
int WRAP(truncate)(const char *p, off_t n) { if (mochi_path(p) && intr()) return -1; return REAL(truncate)(p, n); }
INTERPOSE(truncate)
int WRAP(rename)(const char *a, const char *b) { if (mochi_path(a) && intr()) return -1; return REAL(rename)(a, b); }
INTERPOSE(rename)
int WRAP(unlink)(const char *p) { if (mochi_path(p) && intr()) return -1; return REAL(unlink)(p); }
INTERPOSE(unlink)
int WRAP(mkdir)(const char *p, mode_t m) { if (mochi_path(p) && intr()) return -1; return REAL(mkdir)(p, m); }
INTERPOSE(mkdir)
int WRAP(stat)(const char *p, struct stat *s) { if (mochi_path(p) && intr()) return -1; return REAL(stat)(p, s); }
INTERPOSE(stat)
int WRAP(lstat)(const char *p, struct stat *s) { if (mochi_path(p) && intr()) return -1; return REAL(lstat)(p, s); }
INTERPOSE(lstat)

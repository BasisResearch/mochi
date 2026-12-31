/* Test shim for tools/remote/eintr_test.sh: interrupted system calls in mochi's
   store layer. Loaded with DYLD_INSERT_LIBRARIES (macOS) or LD_PRELOAD (Linux). It acts in
   `mochi` and `mochid` only: the programs they run (python3, find, mktemp) inherit the
   library, but install no signal handler, so nothing interrupts their calls. Nor are waits
   for a child or reads of its pipe interrupted: Lean's runtime crashes on an EINTR there,
   which Mochi cannot catch. The client installs no handler and mochid starts no child, so
   neither meets one outside this shim.
*/
#define _GNU_SOURCE
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef __APPLE__
#define NAME getprogname()
#else
#define NAME program_invocation_short_name
#endif

static int rate = -1;
static long at, calls;
static char hit[600];
static unsigned seed = 1;
static char tracked[65536];
static long injected, partial, signals;

static void init(void) {
  if (rate >= 0) return;
  if (strncmp(NAME, "mochi", 5)) { rate = 0; return; }
  const char *r = getenv("EINTR_RATE");
  rate = r ? atoi(r) : 0;
  const char *k = getenv("EINTR_AT");
  at = k ? atol(k) : 0;
  const char *s = getenv("EINTR_SEED");
  seed = s ? (unsigned)atoi(s) : (unsigned)getpid();
}
static int all = -1;
static int mochi_path(const char *p) {
  if (!p) return 0;
  if (all < 0) { const char *a = getenv("EINTR_ALL"); all = a && atoi(a); }
  if (!all) return strstr(p, ".mochi") != NULL;
  static const char *skip[] = {"/proc", "/sys", "/dev", "/etc", "/nix", "/run", "/usr", "/lib"};
  for (size_t i = 0; i < sizeof skip / sizeof *skip; i++) if (!strncmp(p, skip[i], strlen(skip[i]))) return 0;
  return strstr(p, "/.elan/") == NULL && strstr(p, "/.lake/") == NULL;
}
static int coin(int pct) { init(); return pct > 0 && (int)(rand_r(&seed) % 100) < pct; }
static int intr(const char *call, const char *p) {
  init();
  long n = __atomic_add_fetch(&calls, 1, __ATOMIC_RELAXED);
  if (at > 0 ? n != at : !coin(rate)) return 0;
  if (at > 0) snprintf(hit, sizeof hit, " at=%ld call=%s:%s", n, call, p ? p : "");
  injected++; errno = EINTR; return 1;
}
static int fd_tracked(int fd) { return fd >= 0 && fd < 65536 && tracked[fd]; }
static void track(int fd, const char *p) { if (fd >= 0 && fd < 65536) tracked[fd] = mochi_path(p); }

static void on_alarm(int s) { (void)s; signals++; }
static void report(void) {
  const char *f = getenv("EINTR_LOG");
  if (!f) return;
  FILE *o = fopen(f, "a");
  if (o) { fprintf(o, "%d injected=%ld partial=%ld signals=%ld%s\n", getpid(), injected, partial, signals, hit); fclose(o); }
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

/* A daemon is stopped by SIGTERM, which skips atexit: write its counts, then die of it. */
static void on_term(int s) {
  char b[256]; const char *f = getenv("EINTR_LOG");
  int n = snprintf(b, sizeof b, "%d injected=%ld partial=%ld signals=%ld\n", getpid(), injected, partial, signals);
  int fd = f ? REAL(open)(f, O_WRONLY | O_CREAT | O_APPEND, 0644) : -1;
  if (fd >= 0) { if (REAL(write)(fd, b, n) < 0) {} REAL(close)(fd); }
  signal(s, SIG_DFL); raise(s);
}
__attribute__((constructor)) static void start(void) {
  init();
  if (strncmp(NAME, "mochi", 5)) return;
  atexit(report);
  if (!strcmp(NAME, "mochid")) signal(SIGTERM, on_term);
  const char *us = getenv("EINTR_SIGNAL");
  if (us && atoi(us) > 0) {
    struct sigaction sa; memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_alarm; sa.sa_flags = 0;   /* no SA_RESTART: blocking calls fail with EINTR */
    sigaction(SIGALRM, &sa, NULL);
    struct itimerval it = {{0, atoi(us)}, {0, atoi(us)}};
    setitimer(ITIMER_REAL, &it, NULL);
  }
}


int WRAP(open)(const char *p, int fl, ...) {
  va_list a; va_start(a, fl); int m = (fl & O_CREAT) ? va_arg(a, int) : 0; va_end(a);
  if (mochi_path(p) && intr("open", p)) return -1;
  int fd = REAL(open)(p, fl, m); track(fd, p); return fd;
}
INTERPOSE(open)
FILE *WRAP(fopen)(const char *p, const char *m) {
  if (mochi_path(p) && intr("fopen", p)) return NULL;
  FILE *f = REAL(fopen)(p, m); if (f) track(fileno(f), p); return f;
}
INTERPOSE(fopen)
int WRAP(close)(int fd) { if (fd >= 0 && fd < 65536) tracked[fd] = 0; return REAL(close)(fd); }
INTERPOSE(close)
int WRAP(flock)(int fd, int op) { if (fd_tracked(fd) && intr("flock", NULL)) return -1; return REAL(flock)(fd, op); }
INTERPOSE(flock)
ssize_t WRAP(read)(int fd, void *b, size_t n) { if (fd_tracked(fd) && intr("read", NULL)) return -1; return REAL(read)(fd, b, n); }
INTERPOSE(read)
ssize_t WRAP(write)(int fd, const void *b, size_t n) {
  if (fd_tracked(fd)) {
    if (intr("write", NULL)) return -1;
    if (n > 1 && coin(rate)) { partial++; return REAL(write)(fd, b, n / 2); }
  }
  return REAL(write)(fd, b, n);
}
INTERPOSE(write)
int WRAP(fsync)(int fd) { if (fd_tracked(fd) && intr("fsync", NULL)) return -1; return REAL(fsync)(fd); }
INTERPOSE(fsync)
int WRAP(fcntl)(int fd, int cmd, ...) {
  va_list a; va_start(a, cmd); void *arg = va_arg(a, void *); va_end(a);
  if (fd_tracked(fd) && intr("fcntl", NULL)) return -1;
  return REAL(fcntl)(fd, cmd, arg);
}
INTERPOSE(fcntl)
int WRAP(truncate)(const char *p, off_t n) { if (mochi_path(p) && intr("truncate", p)) return -1; return REAL(truncate)(p, n); }
INTERPOSE(truncate)
int WRAP(rename)(const char *a, const char *b) { if (mochi_path(a) && intr("rename", a)) return -1; return REAL(rename)(a, b); }
INTERPOSE(rename)
int WRAP(unlink)(const char *p) { if (mochi_path(p) && intr("unlink", p)) return -1; return REAL(unlink)(p); }
INTERPOSE(unlink)
int WRAP(mkdir)(const char *p, mode_t m) { if (mochi_path(p) && intr("mkdir", p)) return -1; return REAL(mkdir)(p, m); }
INTERPOSE(mkdir)
int WRAP(stat)(const char *p, struct stat *s) { if (mochi_path(p) && intr("stat", p)) return -1; return REAL(stat)(p, s); }
INTERPOSE(stat)
int WRAP(lstat)(const char *p, struct stat *s) { if (mochi_path(p) && intr("lstat", p)) return -1; return REAL(lstat)(p, s); }
INTERPOSE(lstat)
static int quiet(sigset_t *old) {
  sigset_t s; sigemptyset(&s); sigaddset(&s, SIGALRM);
  return pthread_sigmask(SIG_BLOCK, &s, old);
}
static int fifo(FILE *f) { struct stat s; return fstat(fileno(f), &s) == 0 && S_ISFIFO(s.st_mode); }
pid_t WRAP(waitpid)(pid_t p, int *st, int o) {
  sigset_t old; quiet(&old);
  pid_t r = REAL(waitpid)(p, st, o); int e = errno;
  pthread_sigmask(SIG_SETMASK, &old, NULL); errno = e; return r;
}
INTERPOSE(waitpid)
size_t WRAP(fread)(void *b, size_t k, size_t n, FILE *f) {
  if (!fifo(f)) return REAL(fread)(b, k, n, f);
  sigset_t old; quiet(&old);
  size_t r = REAL(fread)(b, k, n, f); int e = errno;
  pthread_sigmask(SIG_SETMASK, &old, NULL); errno = e; return r;
}
INTERPOSE(fread)
int WRAP(rmdir)(const char *p) { if (mochi_path(p) && intr("rmdir", p)) return -1; return REAL(rmdir)(p); }
INTERPOSE(rmdir)
int WRAP(link)(const char *a, const char *b) { if (mochi_path(b) && intr("link", b)) return -1; return REAL(link)(a, b); }
INTERPOSE(link)
int WRAP(symlink)(const char *a, const char *b) { if (mochi_path(b) && intr("symlink", b)) return -1; return REAL(symlink)(a, b); }
INTERPOSE(symlink)
int WRAP(chmod)(const char *p, mode_t m) { if (mochi_path(p) && intr("chmod", p)) return -1; return REAL(chmod)(p, m); }
INTERPOSE(chmod)
ssize_t WRAP(readlink)(const char *p, char *b, size_t n) { if (mochi_path(p) && intr("readlink", p)) return -1; return REAL(readlink)(p, b, n); }
INTERPOSE(readlink)
DIR *WRAP(opendir)(const char *p) { if (mochi_path(p) && intr("opendir", p)) return NULL; return REAL(opendir)(p); }
INTERPOSE(opendir)

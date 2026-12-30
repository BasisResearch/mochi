/*
 * C27-T-M2: `mochi log|history|blame|show ... --remote URL` read from the local
 * mirror when it is current, before the Lean runtime starts.
 *
 * Runs as an ELF/Mach-O constructor in the `mochi` binary (linked as an object,
 * so it is always kept). When all of these hold it execs `mread` (installed
 * beside `mochi`, or $MOCHI_MREAD) and never returns:
 *   - argv is `mochi CMD ARGS... --remote URL` with CMD one of log, history,
 *     blame, show, and neither --json nor --fresh is given;
 *   - MOCHI_NO_MIRROR is not set;
 *   - the mirror ($MOCHI_MIRROR, default $HOME/.cache/mochi/mirror) has its
 *     tables (r/state) and a `synced` file naming URL, written by `mochi mirror`
 *     after its last sync, no older than $MOCHI_MIRROR_MAX_AGE seconds (60).
 * `show N` is spawned with `--miss 3` and waited for instead: a change the mirror
 * lacks (not landed on main, or a merge) is then asked of the server.
 * Otherwise (or if the exec fails) it returns and the client asks the server.
 * The release check runs before this choice (docs/TCB.md). Both readers print the
 * same text (C27-T-M1, tested byte for byte).
 */
#include <stdio.h>
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <time.h>
#include <limits.h>
#include <spawn.h>
#include <errno.h>
#include <sys/wait.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

static int is_cmd(const char *c) {
  return !strcmp(c, "log") || !strcmp(c, "history") || !strcmp(c, "blame") || !strcmp(c, "show");
}

/* The mirror is current for `url`: `synced` names it (first line) and is fresh. */
static int current(const char *dir, const char *url) {
  char p[PATH_MAX], buf[4096];
  struct stat st;
  if (snprintf(p, sizeof p, "%s/r/state", dir) >= (int)sizeof p || stat(p, &st) != 0) return 0;
  if (snprintf(p, sizeof p, "%s/synced", dir) >= (int)sizeof p || stat(p, &st) != 0) return 0;
  long max = 60;
  const char *m = getenv("MOCHI_MIRROR_MAX_AGE");
  if (m && *m) { /* digits only (strtol: glibc 2.38 renames it, Lean's sysroot lacks it) */
    max = 0;
    for (; *m >= '0' && *m <= '9' && max < 100000000L; m++) max = max * 10 + (*m - '0');
  }
  time_t now = time(0);
  if (now - st.st_mtime > max || st.st_mtime > now + 5) return 0;
  int fd = open(p, O_RDONLY);
  if (fd < 0) return 0;
  ssize_t n = read(fd, buf, sizeof buf - 1);
  close(fd);
  if (n <= 0) return 0;
  buf[n] = 0;
  char *nl = strchr(buf, '\n');
  if (nl) *nl = 0;
  size_t ul = strlen(url);
  while (ul > 0 && url[ul - 1] == '/') ul--;
  return strlen(buf) == ul && !strncmp(buf, url, ul);
}

/* `mread` beside this executable. */
static int mread_path(char *out, size_t cap) {
  const char *e = getenv("MOCHI_MREAD");
  if (e && *e) { if (strlen(e) >= cap) return 0; strcpy(out, e); return 1; }
  char self[PATH_MAX];
#ifdef __APPLE__
  uint32_t sz = sizeof self;
  if (_NSGetExecutablePath(self, &sz) != 0) return 0;
#else
  ssize_t n = readlink("/proc/self/exe", self, sizeof self - 1);
  if (n <= 0) return 0;
  self[n] = 0;
#endif
  char *slash = strrchr(self, '/');
  if (!slash) return 0;
  slash[1] = 0;
  if (strlen(self) + 6 > cap) return 0;
  strcpy(out, self);
  strcat(out, "mread");
  return 1;
}

/* A managed installation checks the release before either the mirror or
 * Lean consumes the command. Only the check runs in the sanitised process.
 * Keep argv, stdio, cwd and the original environment for execv. */
static unsigned char managed;
unsigned char mochi_managed_client(void) { return managed; }

static int installed(char *out, char *home) {
  const char *h = getenv("HOME");
  if (!h || strchr(h, ':') || h[0] != '/' || !realpath(h, home)) return 0;
  char path[PATH_MAX], resolved[PATH_MAX];
#ifdef __APPLE__
  uint32_t size = sizeof path;
  if (_NSGetExecutablePath(path, &size) || !realpath(path, resolved)) return 0;
  strcpy(path, resolved);
#else
  ssize_t n = readlink("/proc/self/exe", path, sizeof path - 1);
  if (n <= 0 || n == sizeof path - 1) return 0;
  path[n] = 0;
  if (n > 10 && !strcmp(path + n - 10, " (deleted)")) path[n - 10] = 0;
#endif
  const char *slots[] = {"/.local/bin/mochi", "/mochi-host/bin/mochi"};
  for (size_t i = 0; i < sizeof slots / sizeof *slots; i++) {
    if (snprintf(out, PATH_MAX, "%s%s", home, slots[i]) >= PATH_MAX) continue;
    if (!strcmp(path, out) && realpath(out, resolved) && !strcmp(out, resolved)) return (int)i + 1;
  }
  return 0;
}

/* This parent remains outside the worker group. Even a blocked lock,
 * DNS lookup, decompressor or candidate probe shares this deadline. */
uint32_t mochi_release_budget_ms(void) { return 60000; }

static void stop_update(const char *why) {
  fprintf(stderr, "mochi: %s; command not run\n", why);
  _exit(1);
}

static uint64_t monotonic_ms(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts)) stop_update("cannot read update clock");
  return (uint64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static void preflight(int argc, char **argv) {
  char exe[PATH_MAX], home[PATH_MAX];
  managed = installed(exe, home);
  if (!managed) return;
  if (argc > 1 && (!strcmp(argv[1], "version") || !strcmp(argv[1], "--version") ||
                   !strcmp(argv[1], "upgrade") || !strcmp(argv[1], "--check-release"))) return;
  char pidbuf[32];
  snprintf(pidbuf, sizeof pidbuf, "%ld", (long)getpid());
  const char *checked = getenv("MOCHI_CHECKED_PID");
  if (checked && !strcmp(checked, pidbuf)) {
    unsetenv("MOCHI_CHECKED_PID");
    return;
  }

  uint64_t deadline = monotonic_ms() + mochi_release_budget_ms();
  char homevar[PATH_MAX + 6], path[PATH_MAX + 96];
  snprintf(homevar, sizeof homevar, "HOME=%s", home);
  snprintf(path, sizeof path, "PATH=/usr/bin:/bin:/run/current-system/sw/bin:%s/.elan/bin", home);
  char *env[] = {homevar, path, "MOCHI_TELEMETRY=0", "MOCHI_RELEASE_WORKER=1", NULL};
  char *args[] = {exe, "--check-release", NULL};
  posix_spawn_file_actions_t actions;
  posix_spawnattr_t attr;
  if (posix_spawn_file_actions_init(&actions) || posix_spawnattr_init(&attr) ||
      posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP) ||
      posix_spawnattr_setpgroup(&attr, 0) ||
      posix_spawn_file_actions_addopen(&actions, 0, "/dev/null", O_RDONLY, 0) ||
      posix_spawn_file_actions_addopen(&actions, 1, "/dev/null", O_WRONLY, 0))
    stop_update("cannot prepare release worker");
  pid_t child;
  int err = posix_spawn(&child, exe, &actions, &attr, args, env);
  posix_spawn_file_actions_destroy(&actions);
  posix_spawnattr_destroy(&attr);
  if (err) stop_update(strerror(err));

  for (;;) {
    int status;
    pid_t r = waitpid(child, &status, WNOHANG);
    if (r < 0 && errno != EINTR) stop_update("cannot wait for release worker");
    if (monotonic_ms() >= deadline) {
      if (r != child) kill(-child, SIGKILL);
      fprintf(stderr, "mochi: client update exceeded %u ms; command not run\n",
              mochi_release_budget_ms());
      _exit(1);
    }
    if (r == child) {
      if (!WIFEXITED(status)) stop_update("release worker interrupted");
      if (WEXITSTATUS(status) != 0) stop_update("release check failed");
      break;
    }
    struct timespec pause = {0, 10000000};
    nanosleep(&pause, NULL);
  }
  /* The checked path may have changed even before this constructor ran.
   * Never fall through to the original mapped image on exec failure. */
  if (setenv("MOCHI_CHECKED_PID", pidbuf, 1)) stop_update("cannot prepare client exec");
  execv(exe, argv);
  stop_update(strerror(errno));
}

__attribute__((constructor)) static void mochi_dispatch(int argc, char **argv, char **envp) {
  if (argv) preflight(argc, argv);
  if (argc < 4 || !argv || !is_cmd(argv[1]) || getenv("MOCHI_NO_MIRROR")) return;
  const char *url = 0;
  int keep = 0;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "--json") || !strcmp(argv[i], "--fresh")) return;
    if (!strcmp(argv[i], "--remote") && i + 1 < argc) { url = argv[++i]; continue; }
    keep++;
  }
  if (!url || keep > 3) return;
  char dir[PATH_MAX];
  const char *d = getenv("MOCHI_MIRROR");
  if (d && *d) { if (strlen(d) >= sizeof dir) return; strcpy(dir, d); }
  else {
    const char *h = getenv("HOME");
    if (!h || snprintf(dir, sizeof dir, "%s/.cache/mochi/mirror", h) >= (int)sizeof dir) return;
  }
  if (!current(dir, url)) return;
  char mr[PATH_MAX];
  if (!mread_path(mr, sizeof mr) || access(mr, X_OK) != 0) return;
  char *nargv[10];
  int k = 0;
  nargv[k++] = mr;
  nargv[k++] = argv[1];
  nargv[k++] = dir;
  for (int i = 2; i < argc && k < 7; i++) {
    if (!strcmp(argv[i], "--remote")) { i++; continue; }
    nargv[k++] = argv[i];
  }
  int digits = !strcmp(argv[1], "show") && k == 4 && nargv[3][0] != 0;
  for (const char *q = nargv[3]; digits && *q; q++) if (*q < '0' || *q > '9') digits = 0;
  if (digits) {
    nargv[k++] = "--miss";
    nargv[k++] = "3";
    nargv[k] = 0;
    pid_t pid;
    int st;
    if (posix_spawn(&pid, mr, 0, 0, nargv, envp) != 0) return;
    while (waitpid(pid, &st, 0) < 0) if (errno != EINTR) _exit(1);
    if (WIFEXITED(st) && WEXITSTATUS(st) == 3) return;
    _exit(WIFEXITED(st) ? WEXITSTATUS(st) : 1);
  }
  nargv[k] = 0;
  execve(mr, nargv, envp);
}

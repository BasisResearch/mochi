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
 * Trusted (docs/TCB.md): it only chooses which reader answers; both print the
 * same text (C27-T-M1, tested byte for byte).
 */
#include <stdio.h>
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

__attribute__((constructor)) static void mochi_dispatch(int argc, char **argv, char **envp) {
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

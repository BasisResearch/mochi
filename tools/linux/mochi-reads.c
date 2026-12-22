/* mochi-reads: record the files opened under a directory, from the kernel (Linux fanotify).
 *
 * Usage: mochi-reads ROOT >> LOG      (as root: fanotify filesystem marks need CAP_SYS_ADMIN)
 *
 * For every open (FAN_OPEN) and read (FAN_ACCESS) of a file or directory whose path is under
 * ROOT/, by any process, prints one line and flushes it:
 *
 *     <pid> <o|r> <f|d> <absolute path>
 *
 * o = opened, r = read from; f = file, d = directory. Two other lines, which `ReadCapture.parseLine`
 * skips: `mochi-reads 2` at the start, and `lost` for an event with no path to print, above all the
 * kernel's report that its queue overflowed and opens were dropped. No parsing, no attribution
 * to workspaces, no filtering by process. The read set is computed from these lines by
 * `Mochi.Impl.ReadCapture.sliceReadSet` (proved), and `mochi land` waits for its own barrier line
 * (spec/ReadHook.lean). Trusted: listed in docs/TCB.md.
 *
 * Limits (docs/linux.md): stat() without open is not reported; a path containing a newline
 * would split its line; events on files outside ROOT are discarded here.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/fanotify.h>
#include <sys/stat.h>
#include <unistd.h>

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: mochi-reads ROOT\n");
    return 2;
  }
  char root[PATH_MAX];
  if (!realpath(argv[1], root)) {
    perror("mochi-reads: realpath");
    return 1;
  }
  size_t n = strlen(root);
  int fan = fanotify_init(FAN_CLASS_NOTIF | FAN_CLOEXEC, O_RDONLY | O_LARGEFILE | O_CLOEXEC);
  if (fan < 0) {
    perror("mochi-reads: fanotify_init");
    return 1;
  }
  if (fanotify_mark(fan, FAN_MARK_ADD | FAN_MARK_FILESYSTEM, FAN_OPEN | FAN_ACCESS | FAN_ONDIR, AT_FDCWD, root) < 0) {
    perror("mochi-reads: fanotify_mark");
    return 1;
  }
  setvbuf(stdout, NULL, _IOLBF, 0);
  fprintf(stderr, "mochi-reads: watching %s\n", root);
  puts("mochi-reads 2");
  static char buf[1 << 16] __attribute__((aligned(__alignof__(struct fanotify_event_metadata))));
  for (;;) {
    ssize_t len = read(fan, buf, sizeof buf);
    if (len < 0) {
      if (errno == EINTR) continue;
      perror("mochi-reads: read");
      return 1;
    }
    struct fanotify_event_metadata *m = (struct fanotify_event_metadata *)buf;
    for (; FAN_EVENT_OK(m, len); m = FAN_EVENT_NEXT(m, len)) {
      if (m->fd < 0) {
        puts("lost");
        continue;
      }
      char proc[64], path[PATH_MAX];
      snprintf(proc, sizeof proc, "/proc/self/fd/%d", m->fd);
      ssize_t k = readlink(proc, path, sizeof path - 1);
      if (k <= 0 || (size_t)k == sizeof path - 1) {
        puts("lost");
      } else {
        path[k] = 0;
        if ((size_t)k > n && strncmp(path, root, n) == 0 && path[n] == '/') {
          struct stat st;
          char t = (fstat(m->fd, &st) == 0 && S_ISDIR(st.st_mode)) ? 'd' : 'f';
          printf("%d %c %c %s\n", (int)m->pid, (m->mask & FAN_ACCESS) ? 'r' : 'o', t, path);
        }
      }
      close(m->fd);
    }
    if (ferror(stdout)) {  /* the log has a hole, so stop: nothing after it may be trusted */
      perror("mochi-reads: write");
      return 1;
    }
  }
}

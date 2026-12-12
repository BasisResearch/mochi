/* C27-D-overcap: a plan computed in a forked child (spec/Mochid.lean `planChild`,
   Mochi/Remote/PlanChild.lean; trusted, listed in docs/TCB.md).

   mochid_plan_child(f, cap, ms): fork. The child limits its address space to
   its size now plus `cap` bytes (Linux: RLIMIT_AS; elsewhere no limit, the
   time cap only), applies the Lean closure `f : Unit -> ByteArray` (pure: the
   plan's encoding), writes the bytes to a pipe and ends with _exit (no atexit
   handlers, nothing of the parent's flushed twice). The parent reads them
   until the child closes the pipe, at most `ms` milliseconds, then kills the
   child if it is still running and reaps it.

   Returns (status, bytes): 0 the child's bytes, whole (it exited 0 and wrote
   exactly the length it announced); 1 past the time cap (killed); 2 the child
   ended otherwise (out of memory under its limit, or a crash); 3 no child
   (pipe or fork failed: the caller plans in-process, as before).
   Every call is made again on EINTR. */
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>

static uint64_t mono_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000 + (uint64_t)ts.tv_nsec / 1000000;
}

static int write_all(int fd, const uint8_t *p, size_t n) {
  while (n > 0) {
    ssize_t k = write(fd, p, n);
    if (k < 0) { if (errno == EINTR) continue; return -1; }
    p += k; n -= (size_t)k;
  }
  return 0;
}

/* (No stdio here: Lean links against an older C library than the system
   compiler's headers name, e.g. fscanf as __isoc23_fscanf.) */
static void limit_as(uint64_t cap) {
#ifdef __linux__
  char buf[64];
  int fd, k;
  do fd = open("/proc/self/statm", O_RDONLY | O_CLOEXEC); while (fd < 0 && errno == EINTR);
  if (fd < 0) return;
  do k = (int)read(fd, buf, sizeof buf - 1); while (k < 0 && errno == EINTR);
  close(fd);
  if (k <= 0) return;
  uint64_t pages = 0;
  for (int i = 0; i < k && buf[i] >= '0' && buf[i] <= '9'; i++) pages = pages * 10 + (uint64_t)(buf[i] - '0');
  if (pages == 0) return;
  uint64_t now = pages * (uint64_t)sysconf(_SC_PAGESIZE);
  struct rlimit rl = { (rlim_t)(now + cap), (rlim_t)(now + cap) };
  setrlimit(RLIMIT_AS, &rl);
#else
  (void)cap;
#endif
}

static lean_obj_res result(uint8_t status, lean_obj_arg bytes) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(status));
  lean_ctor_set(p, 1, bytes);
  return lean_io_result_mk_ok(p);
}

static void reap(pid_t pid, int *st) {
  while (waitpid(pid, st, 0) < 0 && errno == EINTR) {}
}

LEAN_EXPORT lean_obj_res mochid_plan_child(lean_obj_arg f, uint64_t cap, uint32_t ms, lean_obj_arg w) {
  int fds[2];
  if (pipe(fds) != 0) { lean_dec(f); return result(3, lean_alloc_sarray(1, 0, 0)); }
  fcntl(fds[0], F_SETFD, FD_CLOEXEC);
  fcntl(fds[1], F_SETFD, FD_CLOEXEC);
  /* Nothing buffered in the parent's stdio is written again by the child. */
  fflush(NULL);
  pid_t pid = fork();
  if (pid < 0) {
    close(fds[0]); close(fds[1]); lean_dec(f);
    return result(3, lean_alloc_sarray(1, 0, 0));
  }
  if (pid == 0) {
    close(fds[0]);
    limit_as(cap);
    lean_object *b = lean_apply_1(f, lean_box(0));
    uint64_t n = lean_sarray_size(b);
    uint8_t hdr[8];
    for (int i = 0; i < 8; i++) hdr[i] = (uint8_t)(n >> (8 * i));
    int rc = write_all(fds[1], hdr, 8) || write_all(fds[1], lean_sarray_cptr(b), n);
    _exit(rc == 0 ? 0 : 4);
  }
  close(fds[1]);
  lean_dec(f);
  uint64_t deadline = mono_ms() + ms;
  size_t cap_buf = 1 << 16, len = 0;
  uint8_t *buf = malloc(cap_buf);
  int timed_out = 0, read_err = 0;
  for (;;) {
    uint64_t now = mono_ms();
    if (now >= deadline) { timed_out = 1; break; }
    struct pollfd pf = { fds[0], POLLIN, 0 };
    int r = poll(&pf, 1, (int)(deadline - now));
    if (r < 0) { if (errno == EINTR) continue; read_err = 1; break; }
    if (r == 0) { timed_out = 1; break; }
    if (len == cap_buf) {
      uint8_t *nb = realloc(buf, cap_buf * 2);
      if (!nb) { read_err = 1; break; }
      buf = nb; cap_buf *= 2;
    }
    ssize_t k = read(fds[0], buf + len, cap_buf - len);
    if (k < 0) { if (errno == EINTR) continue; read_err = 1; break; }
    if (k == 0) break;
    len += (size_t)k;
  }
  close(fds[0]);
  int st = 0;
  if (timed_out || read_err) kill(pid, SIGKILL);
  reap(pid, &st);
  if (timed_out) { free(buf); return result(1, lean_alloc_sarray(1, 0, 0)); }
  uint64_t n = 0;
  if (len >= 8) for (int i = 0; i < 8; i++) n |= (uint64_t)buf[i] << (8 * i);
  if (read_err || !WIFEXITED(st) || WEXITSTATUS(st) != 0 || len < 8 || n != len - 8) {
    free(buf);
    return result(2, lean_alloc_sarray(1, 0, 0));
  }
  lean_object *out = lean_alloc_sarray(1, n, n);
  memcpy(lean_sarray_cptr(out), buf + 8, n);
  free(buf);
  return result(0, out);
}


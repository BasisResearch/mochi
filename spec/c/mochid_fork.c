/* C27-D-overcap: a plan computed in a forked child (spec/Mochid.lean `planChild`,
   Mochi/Remote/PlanChild.lean; trusted, listed in docs/TCB.md).

   mochid_plan_child(f, cap, ms): fork. The child limits its address space to
   its size now plus `cap` bytes (Linux: RLIMIT_AS; elsewhere no limit, the
   time cap only), applies the Lean closure `f : Unit -> ByteArray` (pure: the
   plan's encoding), writes the bytes to a pipe, flushes its own stdio so that output
   from inside the child is not lost, and ends with _exit (no atexit
   handlers, nothing of the parent's flushed twice). The parent reads them
   until the child closes the pipe, at most `ms` milliseconds, then kills the
   child if it is still running and reaps it.

   Returns (status, bytes): 0 the child's bytes, whole (it exited 0 and wrote
   exactly the length it announced); 1 past the time cap (killed); 2 the child
   ended otherwise (a crash, a non-zero exit, or a short write) -- NOT the
   memory cap; 3 no child (pipe or fork failed: the caller plans in-process, as
   before); 5 past the memory cap (killed), measured as the child's private
   resident memory.
   Every call is made again on EINTR.

   C27-R-childcap: the memory cap is what the child has actually USED, not what
   it has reserved. It used to be RLIMIT_AS alone, and that refused children for
   reserving: measured on a production copy, the daemon and its planning
   children peak at 23,430 MB of address space against 4,533 MB of resident
   memory -- one child sample held 19,001 MB reserved and never touched -- so a
   child refused at a 40 GB RLIMIT_AS had used about a fifth of that. Worse, a
   status 2 was reported to the operator as the memory cap although it is
   returned for a crash, a non-zero exit (the Lean closure throwing is _exit 4)
   or a short write. The parent now samples the child's private resident memory
   (/proc/PID/smaps_rollup, Private_Clean plus Private_Dirty) every SAMPLE_MS and kills it past
   `cap`, so `--land-mem-mb 40000` means 40 GB of memory held. RLIMIT_AS stays
   only as a loose guard against a runaway reservation, at eight times `cap`,
   which the 5x reserve-to-use ratio above puts well clear of honest plans. */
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
  /* A guard against a runaway reservation only; the real cap is the parent's
     private-resident sampling. Eight times `cap` clears the measured 5x
     reserve-to-use ratio (C27-R-childcap). */
  uint64_t guard = (cap > (uint64_t)-1 / 8) ? (uint64_t)-1 : cap * 8;
  struct rlimit rl = { (rlim_t)(now + guard), (rlim_t)(now + guard) };
  setrlimit(RLIMIT_AS, &rl);
#else
  (void)cap;
#endif
}

/* The child's private resident memory, including copy-on-write pages. statm's
   shared count excludes anonymous pages still shared with the parent; use the
   Private_Clean and Private_Dirty totals from smaps_rollup instead. Return 0
   when unavailable, which never refuses on its own. No stdio, as above. */
static uint64_t private_rss(pid_t pid) {
#ifdef __linux__
  char path[64], buf[4096];
  int fd, k, i = 0, seen = 0;
  uint64_t priv = 0;
  /* "/proc/" + up to 20 digits + "/smaps_rollup" fits in 64. */
  const char *d = "/proc/"; char *q = path;
  while (*d) *q++ = *d++;
  {
    char tmp[24]; int t = 0; unsigned long v = (unsigned long)pid;
    if (v == 0) tmp[t++] = '0';
    while (v) { tmp[t++] = (char)('0' + (v % 10)); v /= 10; }
    while (t) *q++ = tmp[--t];
  }
  d = "/smaps_rollup"; while (*d) *q++ = *d++;
  *q = 0;
  do fd = open(path, O_RDONLY | O_CLOEXEC); while (fd < 0 && errno == EINTR);
  if (fd < 0) return 0;
  do k = (int)read(fd, buf, sizeof buf - 1); while (k < 0 && errno == EINTR);
  close(fd);
  if (k <= 0) return 0;
  buf[k] = 0;
  while (i < k) {
    int bit = 0;
    if (k - i >= 14 && strncmp(buf + i, "Private_Clean:", 14) == 0) bit = 1;
    if (k - i >= 14 && strncmp(buf + i, "Private_Dirty:", 14) == 0) bit = 2;
    if (bit && !(seen & bit)) {
      i += 14;
      while (i < k && buf[i] == ' ') i++;
      uint64_t v = 0;
      while (i < k && buf[i] >= '0' && buf[i] <= '9') { v = v * 10 + (uint64_t)(buf[i] - '0'); i++; }
      priv += v;
      seen |= bit;
    }
    while (i < k && buf[i] != '\n') i++;
    if (i < k) i++;
  }
  return seen == 3 ? priv * 1024 : 0;
#else
  (void)pid; return 0;
#endif
}

/* An O(1) UPPER BOUND on private_rss, for screening it. statm's resident total
   counts every resident page, shared ones included, so it is never below
   Private_Clean plus Private_Dirty: measured on a live production daemon,
   resident 3,775,632 kB against a private total of 3,749,612 kB. Reading it
   costs 4.5 us against smaps_rollup's 18 ms on that same 3.6 GB process,
   because smaps_rollup walks every page table entry and statm does not
   (C31-R-speed-probe-cost). Return 0 when unavailable, as private_rss does, so
   the caller falls back to the exact figure rather than skipping the cap. */
static uint64_t resident_rss(pid_t pid) {
#ifdef __linux__
  char path[64], buf[128];
  int fd, k, i = 0, field = 0;
  uint64_t pages = 0;
  const char *d = "/proc/"; char *q = path;
  while (*d) *q++ = *d++;
  {
    char tmp[24]; int t = 0; unsigned long v = (unsigned long)pid;
    if (v == 0) tmp[t++] = '0';
    while (v) { tmp[t++] = (char)('0' + (v % 10)); v /= 10; }
    while (t) *q++ = tmp[--t];
  }
  d = "/statm"; while (*d) *q++ = *d++;
  *q = 0;
  do fd = open(path, O_RDONLY | O_CLOEXEC); while (fd < 0 && errno == EINTR);
  if (fd < 0) return 0;
  do k = (int)read(fd, buf, sizeof buf - 1); while (k < 0 && errno == EINTR);
  close(fd);
  if (k <= 0) return 0;
  buf[k] = 0;
  /* field 0 is total address space, field 1 the resident total. */
  while (i < k && field < 1) { if (buf[i] == ' ') field++; i++; }
  if (field < 1) return 0;
  while (i < k && buf[i] >= '0' && buf[i] <= '9') { pages = pages * 10 + (uint64_t)(buf[i] - '0'); i++; }
  if (pages == 0) return 0;
  return pages * (uint64_t)sysconf(_SC_PAGESIZE);
#else
  (void)pid; return 0;
#endif
}

/* Is the child over `cap` on the figure the cap is defined in? Screen with the O(1)
   bound and pay for smaps_rollup's page-table walk only when it might be over. The
   decision is exactly "private_rss > cap": resident_rss is never below private_rss,
   so a child that passes the screen is under the cap on the exact figure too, and a
   0 means statm was unavailable, in which case the exact probe runs as it always did
   (C31-R-speed-probe-cost). */
/* An upper bound on `pid`'s private resident memory that is EXACT whenever it matters.
   statm's resident total already answers the question when it is within `cap` -- private can
   only be smaller, so the cap is not reached either way -- and the exact smaps_rollup figure
   is paid for only when it is not. About 2 us in the common case, and the page-table walk
   only for a process that is about to be refused.

   This exists because sampling alone cannot catch a FAST child (C31-R-childcap-fast): the
   parent's first probe is at about 0 ms, when `fork` has left every page shared copy-on-write
   and the private total is near zero, and a plan that finishes inside the next SAMPLE_MS is
   never looked at again. On the box (32 cores) a plan completes in about 117 ms -- one probe
   tick -- so a 1 MB cap did not refuse it. The delivery-time check cannot save it either: by
   then the child has exited and /proc is gone. So the CHILD measures itself, once, at the
   moment its result is complete, and the parent enforces on that. */
static uint64_t measured_rss(pid_t pid, uint64_t cap) {
  uint64_t r = resident_rss(pid);
  if (r == 0) return private_rss(pid);
  if (cap && r <= cap) return r;
  return private_rss(pid);
}

static int over_cap(pid_t pid, uint64_t cap, int probe_when_unknown) {
  uint64_t rss = resident_rss(pid);
  /* statm reads 0 for a child that has exited or is a zombie as well as for one
     whose statm cannot be read. On the timer that means "fall back to the exact
     probe", which is what this did before the screen existed. At DELIVERY it almost
     always means the child has already gone, and a gone child cannot grow, so there
     is nothing to enforce and walking the page table of a process with no pages is
     pure cost -- it also broke the promise that a child under the cap costs no
     smaps_rollup read at all (C31-R-join-gates). */
  if (rss == 0 && !probe_when_unknown) return 0;
  if (rss == 0 || rss > cap) rss = private_rss(pid);
  return rss > cap;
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
  /* Include fork, closure release and pipe setup in the caller's remaining budget. */
  uint64_t deadline = mono_ms() + ms;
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
    /* Measured HERE, with the result complete and before the process goes away, which is the
       only point at which a fast child's memory can still be seen (`measured_rss`). */
    uint64_t used = cap ? measured_rss(getpid(), cap) : 0;
    uint8_t hdr[16];
    for (int i = 0; i < 8; i++) hdr[i] = (uint8_t)(n >> (8 * i));
    for (int i = 0; i < 8; i++) hdr[8 + i] = (uint8_t)(used >> (8 * i));
    int rc = write_all(fds[1], hdr, 16) || write_all(fds[1], lean_sarray_cptr(b), n);
    /* _exit runs no atexit handler and flushes no stdio, so ANYTHING the child printed
       through a buffered stream was discarded -- and stdout IS block-buffered whenever
       the daemon's output is redirected to a file, which is how it runs under systemd.
       That is why child-side phase logging produced nothing on Linux (MEM's
       child_plan_phases.sh, 2097/2098): the lines were written and then thrown away, not
       never written. Flush here, after the result is on the pipe, so the diagnosis is
       available to anyone instrumenting inside the child. Safe against duplication: the
       parent does fflush(NULL) BEFORE fork, so the child inherits nothing buffered and
       can only be flushing what it produced itself. The pipe write above is write(2) and
       is unaffected either way. */
    fflush(NULL);
    _exit(rc == 0 ? 0 : 4);
  }
  close(fds[1]);
  lean_dec(f);
  size_t cap_buf = 1 << 16, len = 0;
  uint8_t *buf = malloc(cap_buf);
  int timed_out = 0, read_err = 0, over_mem = 0;
  /* Short enough that the cap is enforced promptly. It is only free because the
     probe is screened: an unscreened smaps_rollup at this interval cost 18 ms
     every 100 ms per watched child on production's 3.6 GB daemon, which perf
     put at 6.1% of all daemon CPU (C31-R-speed-probe-cost). */
  const int SAMPLE_MS = 100;
  uint64_t next_sample = 0;
  for (;;) {
    uint64_t now = mono_ms();
    if (now >= deadline) { timed_out = 1; break; }
    /* A readable pipe can deliver hundreds of chunks without a timeout.
       Probing smaps_rollup per chunk made a 25 MB reply spend 46 s in probes.
       Leave SAMPLE_MS between completed probes, as the idle poll already does. */
    if (cap && now >= next_sample) {
      int over = over_cap(pid, cap, 1);
      next_sample = mono_ms() + (uint64_t)SAMPLE_MS;
      if (over) { over_mem = 1; break; }
    }
    /* A probe itself can be slow; do not poll using an expired deadline. */
    now = mono_ms();
    if (now >= deadline) { timed_out = 1; break; }
    uint64_t left = deadline - now;
    int wait_ms = left < (uint64_t)SAMPLE_MS ? (int)left : SAMPLE_MS;
    if (cap) {
      uint64_t until_sample = next_sample > now ? next_sample - now : 0;
      if (until_sample < (uint64_t)wait_ms) wait_ms = (int)until_sample;
    }
    struct pollfd pf = { fds[0], POLLIN, 0 };
    int r = poll(&pf, 1, wait_ms);
    if (r < 0) { if (errno == EINTR) continue; read_err = 1; break; }
    /* a sampling tick, not the time cap: only the deadline above ends the loop */
    if (r == 0) continue;
    if (len == cap_buf) {
      uint8_t *nb = realloc(buf, cap_buf * 2);
      if (!nb) { read_err = 1; break; }
      buf = nb; cap_buf *= 2;
    }
    ssize_t k = read(fds[0], buf + len, cap_buf - len);
    if (k < 0) { if (errno == EINTR) continue; read_err = 1; break; }
    if (k == 0) break;
    len += (size_t)k;
    /* C31-R-join-gates: a child that grows past the cap and finishes INSIDE one
       sampling interval was never sampled at all, so the cap did not fire and the
       landing was published. Right after `fork` every page is still shared
       copy-on-write, so Private_Clean+Private_Dirty is about zero at the first
       probe (which is at once, `next_sample = 0`) and only grows as the child
       writes; a plan that completes within the next 100 ms is therefore never
       looked at again. Measured: a 1 MB cap let the landing through on 1 run in 4.
       So check on delivery too. The reason this is affordable now and was not
       before -- "Probing smaps_rollup per chunk made a 25 MB reply spend 46 s in
       probes" -- is the screen: statm costs about 2 us against smaps_rollup's
       18 ms on a 3.6 GB child, and the walk happens only for a child already over
       the cheap bound, which is one that is about to be killed anyway. */
    if (cap && over_cap(pid, cap, 0)) { over_mem = 1; break; }
  }
  close(fds[0]);
  int st = 0;
  if (timed_out || read_err || over_mem) kill(pid, SIGKILL);
  reap(pid, &st);
  if (timed_out) { free(buf); return result(1, lean_alloc_sarray(1, 0, 0)); }
  if (over_mem) { free(buf); return result(5, lean_alloc_sarray(1, 0, 0)); }
  uint64_t n = 0, used = 0;
  if (len >= 16) {
    for (int i = 0; i < 8; i++) n |= (uint64_t)buf[i] << (8 * i);
    for (int i = 0; i < 8; i++) used |= (uint64_t)buf[8 + i] << (8 * i);
  }
  /* The child's own measurement at completion. Checked BEFORE the result is accepted, and
     before the short-write test below, so a plan that finished inside one sampling interval
     is still refused as the memory cap and not mistaken for a dead child. */
  if (cap && len >= 16 && used > cap) { free(buf); return result(5, lean_alloc_sarray(1, 0, 0)); }
  if (read_err || !WIFEXITED(st) || WEXITSTATUS(st) != 0 || len < 16 || n != len - 16) {
    free(buf);
    return result(2, lean_alloc_sarray(1, 0, 0));
  }
  lean_object *out = lean_alloc_sarray(1, n, n);
  memcpy(lean_sarray_cptr(out), buf + 16, n);
  free(buf);
  return result(0, out);
}


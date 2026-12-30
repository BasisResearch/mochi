/* One request per connection. accept(2) is the only transfer out of the
   kernel queue: no event-loop prefetch can strand a client at exit. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stddef.h>
#include <netinet/in.h>
#include <poll.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <time.h>
#include <sys/time.h>
#include <unistd.h>

static lean_obj_res fail(const char *what) {
  int e = errno;
  return lean_io_result_mk_error(lean_decode_io_error(e, lean_mk_string(what)));
}

static _Atomic int draining;
static void stop_accepting(int sig) { (void)sig; draining = 1; }

/* First start deposits the listening socket. Later starts get it back as
   fd 3. Never re-bind on an invalid handoff. Type=notify keeps the release
   check behind both publication and listener setup. */
static int ready(int listener, int first) {
  const char *path = getenv("NOTIFY_SOCKET");
  struct sockaddr_un dst = { .sun_family = AF_UNIX };
  if (!path || (*path != '/' && *path != '@') || strlen(path) >= sizeof dst.sun_path) {
    errno = EINVAL; return -1;
  }
  strcpy(dst.sun_path, path);
  if (*path == '@') dst.sun_path[0] = 0;
  char deposit[] = "FDSTORE=1\nFDNAME=mochid\nREADY=1";
  char reuse[] = "READY=1";
  struct iovec iov = { .iov_base = first ? deposit : reuse,
                       .iov_len = first ? sizeof deposit-1 : sizeof reuse-1 };
  struct msghdr msg = { .msg_name = &dst, .msg_namelen = offsetof(struct sockaddr_un, sun_path) + strlen(path),
                        .msg_iov = &iov, .msg_iovlen = 1 };
  union { struct cmsghdr align; char bytes[CMSG_SPACE(sizeof(int))]; } buf = {0};
  if (first) {
    msg.msg_control = buf.bytes;
    msg.msg_controllen = sizeof buf;
    struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
    c->cmsg_level = SOL_SOCKET;
    c->cmsg_type = SCM_RIGHTS;
    c->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(c), &listener, sizeof listener);
  }
  int fd = socket(AF_UNIX, SOCK_DGRAM, 0);
  if (fd < 0) return -1;
  int rc;
  do rc = sendmsg(fd, &msg, 0); while (rc < 0 && errno == EINTR);
  int e = errno;
  close(fd);
  errno = e;
  return rc;
}

static int matches(int fd, const struct sockaddr_in *addr) {
  int listening = 0, type = 0;
  struct sockaddr_in bound;
  socklen_t n = sizeof bound, m = sizeof type;
  return getsockname(fd, (struct sockaddr *)&bound, &n) == 0 && n == sizeof bound &&
    bound.sin_family == AF_INET && bound.sin_addr.s_addr == addr->sin_addr.s_addr &&
    bound.sin_port == addr->sin_port &&
    getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &m) == 0 && type == SOCK_STREAM &&
    getsockopt(fd, SOL_SOCKET, SO_ACCEPTCONN, &listening, &m) == 0 && listening;
}

LEAN_EXPORT lean_obj_res mochid_listen(uint16_t port) {
  struct sockaddr_in addr = { .sin_family = AF_INET, .sin_port = htons(port),
                              .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
  int managed = getenv("MOCHID_HANDOFF") != NULL;
  int first = !getenv("LISTEN_FDS");
  int fd;
  if (managed && (!getenv("FDSTORE") || strcmp(getenv("FDSTORE"), "1"))) {
    errno = EINVAL; return fail("mochid requires FileDescriptorStoreMax=1");
  }
  if (!first) {
    char pid[32];
    snprintf(pid, sizeof pid, "%ld", (long)getpid());
    fd = 3;
    if (!managed || strcmp(getenv("LISTEN_FDS"), "1") ||
        !getenv("LISTEN_PID") || strcmp(getenv("LISTEN_PID"), pid) ||
        !getenv("LISTEN_FDNAMES") || strcmp(getenv("LISTEN_FDNAMES"), "mochid") ||
        !matches(fd, &addr)) {
      errno = EINVAL; return fail("invalid mochid listener");
    }
  } else {
    fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return fail("socket");
    int yes = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes) ||
        bind(fd, (struct sockaddr *)&addr, sizeof addr) || listen(fd, 4096))
      return fail("mochid bind/listen");
  }
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) || fcntl(fd, F_SETFL, O_NONBLOCK))
    return fail("mochid listener flags");
  if (managed) {
    struct sigaction sa = { .sa_handler = stop_accepting };
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGTERM, &sa, NULL) || ready(fd, first) < 0)
      return fail("mochid handoff");
  }
  return lean_io_result_mk_ok(lean_box_uint32(fd));
}

/* Once the inherited backlog empties, normal overload limits suffice. */
LEAN_EXPORT lean_obj_res mochid_pending(uint32_t fd) {
  struct pollfd p = { .fd = (int)fd, .events = POLLIN };
  int r;
  do r = poll(&p, 1, 0); while (r < 0 && errno == EINTR);
  if (r < 0) return fail("listener backlog");
  return lean_io_result_mk_ok(lean_box(r > 0));
}

/* Poll with a bound since SIGTERM can run on another thread. An accept
   racing SIGTERM belongs to this process and must also drain. */
LEAN_EXPORT lean_obj_res mochid_accept(uint32_t fd) {
  struct pollfd p = { .fd = (int)fd, .events = POLLIN };
  while (!draining) {
    int r = poll(&p, 1, 100);
    if (r < 0 && errno != EINTR) return fail("listener poll");
    if (r <= 0 || draining) continue;
#ifdef __linux__
    int c = accept4(fd, NULL, NULL, SOCK_CLOEXEC);
#else
    int c = accept(fd, NULL, NULL);
#endif
    if (c < 0) {
      if (errno == EINTR || errno == EAGAIN || errno == ECONNABORTED) continue;
      return fail("accept");
    }
#ifndef __linux__
    if (fcntl(c, F_SETFD, FD_CLOEXEC) || fcntl(c, F_SETFL, 0)) {
      close(c); return fail("client flags");
    }
#endif
    /* A disconnected proxy that stops reading must not wedge shutdown. */
    struct timeval idle = { .tv_sec = 120 };
    if (setsockopt(c, SOL_SOCKET, SO_SNDTIMEO, &idle, sizeof idle)) {
      close(c); return fail("client send timeout");
    }
    return lean_io_result_mk_ok(lean_box_uint32(c));
  }
  close(fd);  /* never shutdown the listener shared with the manager */
  return lean_io_result_mk_ok(lean_box_uint32(UINT32_MAX));
}

static uint64_t millis(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

/* Each admitted handler already has a dedicated thread. Bound each read
   by its remaining budget, even across signals. Empty means EOF/timeout. */
LEAN_EXPORT lean_obj_res mochid_recv(uint32_t fd, uint32_t size, uint64_t ms) {
  uint64_t end = millis() + ms;
  struct pollfd p = { .fd = (int)fd, .events = POLLIN };
  for (;;) {
    uint64_t now = millis();
    if (now >= end) return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    int r = poll(&p, 1, end-now > INT_MAX ? INT_MAX : (int)(end-now));
    if (r < 0 && errno != EINTR) return fail("client poll");
    if (r <= 0) continue;
    lean_object *b = lean_alloc_sarray(1, 0, size);
    ssize_t n = recv(fd, lean_sarray_cptr(b), size, MSG_DONTWAIT);
    if (n >= 0) {
      lean_sarray_set_size(b, n);
      return lean_io_result_mk_ok(b);
    }
    int e = errno;
    lean_dec(b);
    if (e == EINTR || e == EAGAIN) continue;
    errno = e;
    return fail("recv");
  }
}

LEAN_EXPORT lean_obj_res mochid_send(uint32_t fd, b_lean_obj_arg b) {
  size_t left = lean_sarray_size(b);
  const uint8_t *ptr = lean_sarray_cptr(b);
  while (left) {
    ssize_t n = send(fd, ptr, left, MSG_NOSIGNAL);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return fail("send");
    ptr += n;
    left -= n;
  }
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res mochid_shutdown(uint32_t fd) {
  shutdown(fd, SHUT_WR);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res mochid_close(uint32_t fd) {
  close(fd);
  return lean_io_result_mk_ok(lean_box(0));
}

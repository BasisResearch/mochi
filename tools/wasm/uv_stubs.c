/* libuv stand-ins for the wasm build of the Lean runtime (docs/wasm-spike.md).
   Lean v4.34's io.cpp calls a few synchronous libuv functions (stat, link,
   temp files, error strings); emscripten has no libuv, so these do the same
   with POSIX calls, which emscripten provides (MEMFS / NODERAWFS). Trusted
   (docs/TCB.md): only `uv_fs_stat` (used by `System.FilePath.pathExists` /
   `metadata`) and `uv_strerror` run in the spike. Errors are `-errno`, as
   libuv's are on Unix. */
#include <uv.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static void fill(uv_stat_t *d, const struct stat *s) {
  memset(d, 0, sizeof *d);
  d->st_dev = s->st_dev; d->st_mode = s->st_mode; d->st_nlink = s->st_nlink;
  d->st_uid = s->st_uid; d->st_gid = s->st_gid; d->st_rdev = s->st_rdev;
  d->st_ino = s->st_ino; d->st_size = s->st_size; d->st_blksize = s->st_blksize;
  d->st_blocks = s->st_blocks;
  d->st_atim.tv_sec = s->st_atim.tv_sec; d->st_atim.tv_nsec = s->st_atim.tv_nsec;
  d->st_mtim.tv_sec = s->st_mtim.tv_sec; d->st_mtim.tv_nsec = s->st_mtim.tv_nsec;
  d->st_ctim.tv_sec = s->st_ctim.tv_sec; d->st_ctim.tv_nsec = s->st_ctim.tv_nsec;
  d->st_birthtim = d->st_ctim;
}

static void init(uv_fs_t *req, const char *path) {
  memset(req, 0, sizeof *req);
  req->path = path ? strdup(path) : NULL;
}

static int done(uv_fs_t *req, int r) {
  req->result = r < 0 ? -errno : r;
  return r < 0 ? -errno : 0;
}

int uv_fs_stat(uv_loop_t *l, uv_fs_t *req, const char *path, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, path);
  struct stat s; int r = stat(path, &s);
  if (r == 0) fill(&req->statbuf, &s);
  return done(req, r);
}

int uv_fs_lstat(uv_loop_t *l, uv_fs_t *req, const char *path, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, path);
  struct stat s; int r = lstat(path, &s);
  if (r == 0) fill(&req->statbuf, &s);
  return done(req, r);
}

int uv_fs_link(uv_loop_t *l, uv_fs_t *req, const char *a, const char *b, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, a); return done(req, link(a, b));
}

int uv_fs_unlink(uv_loop_t *l, uv_fs_t *req, const char *path, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, path); return done(req, unlink(path));
}

int uv_fs_mkstemp(uv_loop_t *l, uv_fs_t *req, const char *tpl, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, tpl);
  int fd = mkstemp((char *)req->path);
  return done(req, fd);
}

int uv_fs_mkdtemp(uv_loop_t *l, uv_fs_t *req, const char *tpl, uv_fs_cb cb) {
  (void)l; (void)cb; init(req, tpl);
  return done(req, mkdtemp((char *)req->path) ? 0 : -1);
}

void uv_fs_req_cleanup(uv_fs_t *req) { free((void *)req->path); req->path = NULL; }

int uv_os_tmpdir(char *buf, size_t *size) {
  const char *t = "/tmp"; size_t n = strlen(t);
  if (*size <= n) { *size = n + 1; return UV_ENOBUFS; }
  memcpy(buf, t, n + 1); *size = n; return 0;
}

const char *uv_strerror(int err) { return strerror(-err); }
char **uv_setup_args(int argc, char **argv) { (void)argc; return argv; }
unsigned int uv_version(void) { return UV_VERSION_HEX; }

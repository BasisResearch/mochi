/* The two system calls Lean's runtime does not expose, for the `mochi` shell
   (Main.lean, listed in docs/TCB.md). Each returns true on success. */
#include <lean/lean.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/types.h>

/* Make a file or directory durable. On macOS `fsync` does not flush the drive's
   cache; only `fcntl(F_FULLFSYNC)` is a durability barrier, so we require it. */
LEAN_EXPORT lean_obj_res mochi_fsync_path(b_lean_obj_arg path, lean_obj_arg w) {
  int fd = open(lean_string_cstr(path), O_RDONLY);
  if (fd < 0) return lean_io_result_mk_ok(lean_box(0));
#ifdef __APPLE__
  int rc = fcntl(fd, F_FULLFSYNC);
#else
  int rc = fsync(fd);
#endif
  int rc2 = close(fd);
  return lean_io_result_mk_ok(lean_box(rc == 0 && rc2 == 0));
}

/* Truncate (or zero-extend) a file to `n` bytes. */
LEAN_EXPORT lean_obj_res mochi_truncate_path(b_lean_obj_arg path, uint64_t n, lean_obj_arg w) {
  int rc = truncate(lean_string_cstr(path), (off_t)n);
  return lean_io_result_mk_ok(lean_box(rc == 0));
}

/* Workspaces and build outputs from the per-machine object cache
   (Mochi/Shell/Cas.lean, docs/disk.md). */
#include <errno.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#ifdef __APPLE__
#include <sys/clonefile.h>
#else
#include <sys/ioctl.h>
#include <linux/fs.h>
#endif

/* Make `dst` (which must not exist) a copy-on-write clone of `src`: APFS
   `clonefile`, Linux `FICLONE` (btrfs, XFS). False, leaving no `dst`, where the
   file system cannot clone; the caller then copies. */
LEAN_EXPORT lean_obj_res mochi_clone_file(b_lean_obj_arg src, b_lean_obj_arg dst, lean_obj_arg w) {
  const char *s = lean_string_cstr(src), *d = lean_string_cstr(dst);
#ifdef __APPLE__
  int ok = clonefile(s, d, CLONE_NOFOLLOW) == 0;
#else
  int ok = 0;
  int in = open(s, O_RDONLY);
  if (in >= 0) {
    int out = open(d, O_WRONLY | O_CREAT | O_EXCL, 0644);
    if (out >= 0) {
      ok = ioctl(out, FICLONE, in) == 0;
      if (close(out) != 0) ok = 0;
      if (!ok) unlink(d);
    }
    close(in);
  }
#endif
  return lean_io_result_mk_ok(lean_box(ok));
}

/* A hard link `dst` to `src` (`dst` must not exist). */
LEAN_EXPORT lean_obj_res mochi_link_file(b_lean_obj_arg src, b_lean_obj_arg dst, lean_obj_arg w) {
  int ok = link(lean_string_cstr(src), lean_string_cstr(dst)) == 0;
  return lean_io_result_mk_ok(lean_box(ok));
}

/* Bytes available to an unprivileged user on the file system holding `path`
   (0 if it cannot be read). */
LEAN_EXPORT lean_obj_res mochi_free_bytes(b_lean_obj_arg path, lean_obj_arg w) {
  struct statvfs st;
  uint64_t n = 0;
  if (statvfs(lean_string_cstr(path), &st) == 0) n = (uint64_t)st.f_bavail * (uint64_t)st.f_frsize;
  return lean_io_result_mk_ok(lean_box_uint64(n));
}

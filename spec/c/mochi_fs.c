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

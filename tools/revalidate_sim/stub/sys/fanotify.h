/* A stub kernel for tools/revalidate_test.py: a file, an overflow, a directory, an unresolvable fd. */
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#ifndef O_LARGEFILE
#define O_LARGEFILE 0
#endif
enum { FAN_ACCESS = 1, FAN_OPEN = 0x20, FAN_Q_OVERFLOW = 0x4000, FAN_ONDIR = 0x40000000,
       FAN_CLASS_NOTIF = 0, FAN_CLOEXEC = 1, FAN_MARK_ADD = 1, FAN_MARK_FILESYSTEM = 0x100 };
struct fanotify_event_metadata { uint32_t event_len; uint64_t mask; int32_t fd, pid; };
#define FAN_EVENT_OK(m, len) ((len) >= (ssize_t)sizeof *(m))
#define FAN_EVENT_NEXT(m, len) ((len) -= (m)->event_len, (m) + 1)
static int fanotify_init(int flags, int events) { return 900 + 0 * (flags + events); }
static int fanotify_mark(int fan, int flags, int mask, int at, const char *root) {
  return 0 * (fan + flags + mask + at + (int)strlen(root));
}
static ssize_t stub_read(int fan, void *buf, size_t size) {
  static int calls;
  struct fanotify_event_metadata e[] = {{sizeof *e, FAN_OPEN, 901, 7}, {sizeof *e, FAN_Q_OVERFLOW, -1, 0},
                                        {sizeof *e, FAN_ACCESS, 902, 7}, {sizeof *e, FAN_OPEN, 903, 7}};
  if (calls++ || fan != 900 || size < sizeof e) exit(0);
  memcpy(buf, e, sizeof e);
  return sizeof e;
}
static ssize_t stub_readlink(const char *link, char *path, size_t size) {
  int fd = atoi(strrchr(link, '/') + 1);
  if (fd == 903) return -1;
  return snprintf(path, size, "%s%s", getenv("STUB_ROOT"), fd == 901 ? "/file" : "/dir");
}
static int stub_fstat(int fd, struct stat *st) {
  st->st_mode = fd == 902 ? S_IFDIR : S_IFREG;
  return 0;
}
#define read stub_read
#define readlink stub_readlink
#define fstat stub_fstat

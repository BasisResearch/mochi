#!/bin/sh
# Check, on the machine that will hold Mochi stores, what the crash model (spec/Mochi/Swap/FS.lean,
# Plat.ext4) relies on and can be checked without pulling the power. Usage: ext4_check.sh DIR
# (DIR: where stores will live; must not be tmpfs). Needs cc (build.sh installs gcc).
set -u
DIR=${1:-/root}
fail=0
say() { printf '%-58s %s\n' "$1" "$2"; }
bad() { say "$1" "FAIL: $2"; fail=1; }

src=$(findmnt -n -o SOURCE --target "$DIR"); fstype=$(findmnt -n -o FSTYPE --target "$DIR"); opts=$(findmnt -n -o OPTIONS --target "$DIR")
say "filesystem of $DIR" "$fstype on $src"
[ "$fstype" = ext4 ] || bad "ext4" "is $fstype"
case ",$opts," in *,data=writeback,*|*,data=journal,*) bad "data=ordered (Ferrite's ext4 model)" "$opts";; *) say "data=ordered (default; not overridden)" "ok ($opts)";; esac
case ",$opts," in *,nobarrier,*|*,barrier=0,*) bad "write barriers on" "$opts";; *) say "write barriers on" "ok";; esac

# md RAID: flushes must reach every member's cache
dev=$(basename "$(readlink -f "$src")")
if [ -e "/sys/block/$dev/md/level" ]; then
  say "md device $dev" "$(cat /sys/block/$dev/md/level), $(cat /sys/block/$dev/md/array_state)"
  say "  $dev write_cache (flushes passed down)" "$(cat /sys/block/$dev/queue/write_cache)"
  say "  $dev write-intent bitmap (resync after a crash)" "$(cat /sys/block/$dev/md/bitmap/location 2>/dev/null || echo none)"
  for m in /sys/block/$dev/slaves/*; do
    p=$(basename "$m"); disk=$(basename "$(readlink -f /sys/class/block/$p/..)")
    say "  member $p ($disk) write_cache / fua" "$(cat /sys/block/$disk/queue/write_cache) / $(cat /sys/block/$disk/queue/fua)"
  done
fi

# system calls the shell uses: fsync of a file and a directory, rename that refuses a target
t=$(mktemp -d "$DIR/.ext4check.XXXXXX")
cat > "$t/c.c" <<'EOF'
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
#include <errno.h>
#include <string.h>
#include <sys/stat.h>
int main(int argc, char **argv) {
  chdir(argv[1]);
  int f = open("f", O_CREAT | O_WRONLY, 0644); write(f, "x", 1);
  printf("fsync(file) %s\n", fsync(f) == 0 ? "ok" : strerror(errno)); close(f);
  int d = open(".", O_RDONLY | O_DIRECTORY);
  printf("fsync(directory) %s\n", fsync(d) == 0 ? "ok" : strerror(errno)); close(d);
  mkdir("a", 0755); mkdir("b", 0755);
  int r = renameat2(AT_FDCWD, "a", AT_FDCWD, "b", RENAME_NOREPLACE);
  printf("renameat2(RENAME_NOREPLACE) onto an existing dir %s\n", r < 0 && errno == EEXIST ? "refused (EEXIST): ok" : "NOT refused");
  r = renameat2(AT_FDCWD, "a", AT_FDCWD, "free", RENAME_NOREPLACE);
  printf("renameat2(RENAME_NOREPLACE) onto a free name %s\n", r == 0 ? "ok" : strerror(errno));
  return 0;
}
EOF
if cc -o "$t/c" "$t/c.c" 2>/dev/null; then
  out=$("$t/c" "$t")
  printf '%s\n' "$out" | while IFS= read -r line; do say "${line% *}" "${line##* }"; done
  printf '%s\n' "$out" | grep -qv "ok$" && fail=1
else
  bad "compile the syscall check" "no cc"
fi
rm -rf "$t"

echo
echo "Trusted, not checkable here (docs/linux.md): per-file and per-directory operations persist in"
echo "order after a power loss; a torn write persists a prefix; md RAID1 resync after an unclean"
echo "shutdown returns one member's version of each in-flight block."
exit $fail

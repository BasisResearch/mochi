#!/bin/sh
# Build mochi from a clean checkout on bare-metal Ubuntu 26.04 x86_64 (docs/linux.md).
# Usage: build.sh SOURCE [DEST] [REF]
#   SOURCE  anything `git clone` accepts: a URL, or a bundle made with `git bundle create mochi.bundle main`
#   DEST    checkout directory (default /root/mochi); it is replaced
#   REF     branch to check out (default main)
# Needs git and curl (preinstalled on Hetzner's Ubuntu image). Installs gcc if there is no `cc`
# (Lake compiles the C shim spec/c/mochi_fs.c with the system `cc`; Lean's bundled clang has no libc
# headers), elan into ~/.elan, and the toolchain pinned in spec/lean-toolchain. No containers, no VMs.
set -eu
SOURCE=$1
DEST=${2:-/root/mochi}
REF=${3:-main}
ELAN_VERSION=v4.5.0

command -v git >/dev/null && command -v curl >/dev/null || { echo "build.sh: needs git and curl" >&2; exit 1; }
if ! command -v cc >/dev/null; then
  DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends gcc libc6-dev
fi
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL "https://raw.githubusercontent.com/leanprover/elan/$ELAN_VERSION/elan-init.sh" -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path
fi
PATH="$HOME/.elan/bin:$PATH"; export PATH

rm -rf "$DEST"
git clone -q -b "$REF" "$SOURCE" "$DEST"
cd "$DEST/spec"
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake build                  # the library: every definition and proof (default target)
lake build mochi mogi       # the executables
echo "build.sh: built $(git -C "$DEST" rev-parse HEAD) -> $DEST/spec/.lake/build/bin/{mochi,mogi}"

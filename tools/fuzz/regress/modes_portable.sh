#!/bin/sh
# `workspace new` must apply file modes with an invocation that works on BSD chmod as
# well as coreutils: the MBP builds and runs the darwin client, and on 2026-12-20
# `chmod MODE -- PATH` left E1-lead's workspace unusable there with
# "mode application failed: chmod: chmod: --: No such file or directory".
# run_all passes the built client as $1. tools/remote/modes_portable_test.sh has the why.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec sh "$ROOT/tools/remote/modes_portable_test.sh" "${1:-$ROOT/spec/.lake/build/bin/mochi}"

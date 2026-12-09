#!/bin/bash
# C29 measurement (docs/multi-lean.md, "Measured"): disk for Lean projects on two
# toolchains, N workspaces each, with Mochi's shared cache against plain per-workspace
# `.lake` directories.
#
#   tools/multilean_measure.sh WORK N
#
# Projects (each a "seed" built once, then N workspaces made from it):
#   mochi-A, mochi-B   Mochi's spec (this tree) on $TC_A and $TC_B
#   pfr-A, pfr-B       PFR at $PFR_A and $PFR_B (git revisions of $PFR_REPO, with the
#                      toolchains they name); Mathlib from Mathlib's own cache
#   mproj-A, mproj-B   a small Mathlib project on Mathlib tags $ML_A and $ML_B
# For each workspace the sources (and the checked-out packages, as Lake clones them) are
# copied, then `mochi build-cache get` fills every build output from the machine's
# cache (MOCHI_CACHE=WORK/cas). The plain baseline is N copies of the seed's whole tree.
# Sizes are `du -sk` over everything in one run, which counts a hard-linked file once
# (ext4: the box). On APFS, clones share blocks but du counts them each time, so there use
# `df` before and after (see docs/multi-lean.md).
# Everything stays under WORK; nothing else on the machine is written.
set -u
WORK=$1; N=${2:-3}
SRC=$(cd "$(dirname "$0")/.." && pwd)
M=$SRC/spec/.lake/build/bin/mochi
TC_A=${TC_A:-leanprover/lean4:v4.34.1}; TC_B=${TC_B:-leanprover/lean4:v4.37.0-rc1}
PFR_REPO=${PFR_REPO:-https://github.com/teorth/pfr.git}
PFR_A=${PFR_A:-65691129be2d8ca3e164c0822d95a456b88ee259}; PFR_B=${PFR_B:-origin/master}
ML_A=${ML_A:-v4.34.1}; ML_B=${ML_B:-v4.37.0-rc1}
export MOCHI_CACHE=$WORK/cas MATHLIB_CACHE_DIR=$WORK/mathlib-cache XDG_CACHE_HOME=$WORK/xdg
mkdir -p "$WORK/seed" "$WORK/ws" "$MOCHI_CACHE"
LOG=$WORK/measure.log
say() { echo "$*" | tee -a "$LOG"; }
kb() { du -sk "$@" 2>/dev/null | awk '{s+=$1} END {print s+0}'; }
step() { local t0=$(date +%s); "$@" >>"$LOG" 2>&1; local rc=$?; say "  ($(( $(date +%s) - t0 )) s, exit $rc) $*"; return $rc; }

seed_mochi() { # NAME TOOLCHAIN
  local d=$WORK/seed/$1
  [ -f "$d/.built" ] && return 0
  rm -rf "$d"; mkdir -p "$d"; cp -R "$SRC/spec/." "$d/"; rm -rf "$d/.lake"; echo "$2" > "$d/lean-toolchain"
  (cd "$d" && step lake build && step lake build mochi mochid impl_check leanfacts) || return 1
  touch "$d/.built"
}
seed_pfr() { # NAME REV
  local d=$WORK/seed/$1
  [ -f "$d/.built" ] && return 0
  rm -rf "$d"
  [ -d "$WORK/pfr.git" ] || step git clone -q --bare "$PFR_REPO" "$WORK/pfr.git"
  step git clone -q "$WORK/pfr.git" "$d" && (cd "$d" && step git checkout -q "$2") || return 1
  (cd "$d" && step lake exe cache get && step lake build) || return 1
  touch "$d/.built"
}
seed_mproj() { # NAME MATHLIB_TAG
  local d=$WORK/seed/$1
  [ -f "$d/.built" ] && return 0
  rm -rf "$d"; mkdir -p "$d/MProj"
  cat > "$d/lakefile.toml" <<EOF
name = "mproj"
defaultTargets = ["MProj"]
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$2"
[[lean_lib]]
name = "MProj"
EOF
  cat > "$d/MProj.lean" <<'EOF'
import MProj.Basic
EOF
  cat > "$d/MProj/Basic.lean" <<'EOF'
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
/-- A small Mathlib-based development: enough imports to need most of Mathlib's analysis. -/
theorem mproj_rpow (x : ℝ) (hx : 0 < x) : x ^ (1 : ℝ) = x := Real.rpow_one x
theorem mproj_card (s : Finset ℕ) : s.card ≤ s.card + 1 := Nat.le_succ _
EOF
  # the Mathlib tag's toolchain
  (cd "$d" && curl -sfL "https://raw.githubusercontent.com/leanprover-community/mathlib4/$2/lean-toolchain" -o lean-toolchain) || return 1
  (cd "$d" && step lake update && step lake exe cache get && step lake build) || return 1
  touch "$d/.built"
}

workspace_from() { # SEED WS : sources and package checkouts copied, build outputs from the cache
  local s=$WORK/seed/$1 w=$WORK/ws/$2
  rm -rf "$w"; mkdir -p "$w"
  (cd "$s" && tar --exclude=./.lake -cf - .) | (cd "$w" && tar -xf -)
  if [ -d "$s/.lake/packages" ]; then
    mkdir -p "$w/.lake/packages"
    for p in "$s"/.lake/packages/*; do
      (cd "$p" && tar --exclude=./.lake -cf - .) | (mkdir -p "$w/.lake/packages/$(basename "$p")" && cd "$w/.lake/packages/$(basename "$p")" && tar -xf -)
    done
  fi
  (cd "$w" && "$M" build-cache get --dir "$MOCHI_CACHE" >>"$LOG" 2>&1)
}

say "== C29 measure $(date -u +%FT%TZ) on $(hostname), N=$N"
say "seeds:"
seed_mochi mochi-A "$TC_A"; seed_mochi mochi-B "$TC_B"
seed_pfr pfr-A "$PFR_A"; seed_pfr pfr-B "$PFR_B"
seed_mproj mproj-A "$ML_A"; seed_mproj mproj-B "$ML_B"
say "put (one per seed, into the machine cache):"
for s in "$WORK"/seed/*; do
  [ -f "$s/.built" ] || { say "  $(basename "$s"): not built, skipped"; continue; }
  (cd "$s" && step "$M" build-cache put --no-build)
done
say "workspaces:"
for s in "$WORK"/seed/*; do
  [ -f "$s/.built" ] || continue
  for i in $(seq 1 "$N"); do workspace_from "$(basename "$s")" "$(basename "$s")-$i"; done
  # does Lake accept what get placed? (dry run: exit 0 = nothing to rebuild)
  (cd "$WORK/ws/$(basename "$s")-1" && lake build --no-build >/dev/null 2>&1) \
    && say "  $(basename "$s"): lake build --no-build ok in a fresh workspace" \
    || say "  $(basename "$s"): lake build --no-build says rebuild needed"
done
say "sizes (KB; du counts each hard-linked file once):"
printf '%-10s %12s %12s %12s %12s\n' project seed_lake seed_src ws_each_lake ws_each_src | tee -a "$LOG"
for s in "$WORK"/seed/*; do
  [ -f "$s/.built" ] || continue
  n=$(basename "$s")
  printf '%-10s %12s %12s %12s %12s\n' "$n" "$(kb "$s/.lake")" "$(( $(kb "$s") - $(kb "$s/.lake") ))" \
    "$(kb "$WORK/ws/$n-1/.lake")" "$(( $(kb "$WORK/ws/$n-1") - $(kb "$WORK/ws/$n-1/.lake") ))" | tee -a "$LOG"
done
plain=0; for s in "$WORK"/seed/*; do [ -f "$s/.built" ] && plain=$(( plain + N * $(kb "$s") )); done
shared=$(kb "$MOCHI_CACHE" "$WORK"/ws)
say "plain: $N full copies of each seed tree: $plain KB"
say "mochi: machine cache + $N workspaces per seed (one du, links counted once): $shared KB"
say "cache alone: $(kb "$MOCHI_CACHE") KB; mathlib's own cache: $(kb "$MATHLIB_CACHE_DIR") KB"
say "toolchains: $(du -sk ~/.elan/toolchains/* | tr '\n' ' ')"

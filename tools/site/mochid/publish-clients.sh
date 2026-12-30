#!/bin/sh
# Publish mochi clients beside the forge, keyed by protocol version, for `mochi upgrade`
# (docs/mochid.md, "Client upgrades"). Run as root on the box.
#
#   publish-clients.sh [SRC]           the linux client built in SRC (default /srv/mochid-src),
#                                      SRC's source as src.tar.gz, and dl/version (deploy-from-mochi.sh)
#   publish-clients.sh --add PLAT V    a client for PLAT (darwin-arm64, ...) of protocol V, read from
#                                      stdin (tools/site/mochid/deploy.sh, from the MBP)
#
# A new build drops the other platforms' clients (built from an older build), so `mochi upgrade`
# there builds from the published source until deploy.sh adds them again.
#
# Layout under $WWW/dl: version (the deployed protocol), vN/mochi-PLAT, vN/mochi-PLAT.sha256,
# vN/src.tar.gz, vN/src.tar.gz.sha256, vN/head (the build: the change the clients were built
# from, as `mochi version --build` says; written before dl/version), current (protocol and build together). Every file is
# written beside its name and renamed, so a client never fetches half of one.
set -e
WWW=${WWW:-/var/www/mochi}
# Content-addressed M1 packs. A full pack uses the same format with zero
# basis. Retain only this and the immediately preceding generation per slot.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -O2 "$(dirname "$0")/client-pack.c" -o "$tmp/pack"
digest() { sha256sum "$1" | cut -d' ' -f1; }
pack() {
  "$tmp/pack" "$@" > "$tmp/data" || return 1
  gzip -nc6 "$tmp/data" > "$tmp/data.gz" || return 1
  id=$(digest "$tmp/data.gz") || return 1
  cp "$tmp/data.gz" "$objects/$id.tmp" || return 1
  chmod 644 "$objects/$id.tmp" || return 1
  mv -f "$objects/$id.tmp" "$objects/$id.gz" || return 1
  echo "$id"
}
pack_client() {
  objects="$D/packs/$2"
  install -d -m755 "$objects"
  prior="$D/$2"
  [ -f "$prior" ] || prior="$D/.$2.previous"
  target=$(digest "$1")
  full=$(pack "$1")
  old=-; delta=-
  if [ -s "$prior" ]; then
    old=$(digest "$prior")
    delta=$(pack "$1" "$prior")
  fi
  index="$D/$2.m1"
  # A reader of the previous index may still be fetching its pack.
  for f in "$objects"/*.gz; do
    [ -f "$f" ] || continue
    name=${f##*/}; id=${name%.gz}
    case "$id" in "$full"|"$delta") continue ;; esac
    if ! grep -Fq "$id" "$index" 2>/dev/null; then rm -f "$f"; fi
  done
  echo "$target $full $old $delta" >"$index.tmp"
  chmod 644 "$index.tmp"
  mv -f "$index.tmp" "$index"
  rm -f "$D/.$2.previous"
}
put() { # put FILE NAME: FILE as $D/NAME with its .sha256, both by rename
  case "$2" in mochi-*) pack_client "$1" "$2" ;; esac
  chmod 644 "$1"; [ "${2#mochi-}" = "$2" ] || chmod 755 "$1"
  (cd "$(dirname "$1")" && sha256sum "$(basename "$1")" | sed "s/ .*/  $2/") > "$D/$2.sha256.tmp"
  mv -f "$1" "$D/$2"; chmod 644 "$D/$2.sha256.tmp"; mv -f "$D/$2.sha256.tmp" "$D/$2.sha256"
}
# A client built on NixOS CANNOT START ANYWHERE ELSE, and nothing used to notice.
# Lean links the binary against the glibc in the store, so its ELF interpreter is
# /nix/store/<hash>-glibc-<v>/lib/ld-linux-x86-64.so.2, a path that exists on this machine
# and on no other Linux. The 2157 publish on 2026-12-26 shipped exactly that: aws-dev could
# not start it and Legion stayed on 2146 until the lead patched the published file by hand.
# Vibux is the host now, so every release from here has this defect unless it is undone.
#
# Only a store interpreter is touched; a client built on an ordinary Linux is left exactly
# as it is. The binary is patched as the temporary COPY, before `put` renames it into place,
# so a half-patched file is never reachable.
#
# What this does NOT fix: the glibc it was BUILT against. A client built here needs a host
# glibc at least as new, whatever its interpreter says; aws-dev runs the 2157 one, and an
# older distribution may still have to build from the published source.
generic_elf() { # generic_elf FILE: make FILE startable off NixOS, or refuse to publish
  interp=$(readelf -l "$1" 2>/dev/null |
    sed -n 's/.*Requesting program interpreter: \(.*\)\]/\1/p' | head -1)
  case "$interp" in
    /nix/store/*) ;;
    *) return 0 ;;   # already a generic interpreter, or not an ELF we touch
  esac
  case "$(uname -m)" in
    x86_64) want=/lib64/ld-linux-x86-64.so.2 ;;
    aarch64) want=/lib/ld-linux-aarch64.so.1 ;;
    *) echo "publish-clients: a store interpreter on $(uname -m), and no generic path known \
for it; not publishing a client that cannot start" >&2; exit 1 ;;
  esac
  # patchelf is not on this host's PATH; it is in the store like everything else.
  pe=$(command -v patchelf 2>/dev/null || true)
  [ -n "$pe" ] || pe=$(ls -d /nix/store/*-patchelf-*/bin/patchelf 2>/dev/null | head -1)
  [ -n "$pe" ] || { echo "publish-clients: $1 wants the store interpreter $interp and there \
is no patchelf to repoint it; not publishing a client that cannot start anywhere else" >&2
    exit 1; }
  "$pe" --set-interpreter "$want" --remove-rpath "$1"
  now=$(readelf -l "$1" 2>/dev/null |
    sed -n 's/.*Requesting program interpreter: \(.*\)\]/\1/p' | head -1)
  [ "$now" = "$want" ] || { echo "publish-clients: repointing $1 left its interpreter as \
'$now', not '$want'; not publishing it" >&2; exit 1; }
  echo "publish-clients: repointed the interpreter of $(basename "$1") from $interp to $want"
}

if [ "$1" = --add ]; then
  plat=$2; v=$3
  case "$plat" in *[!a-z0-9_-]*|'') echo "publish-clients: bad platform '$plat'" >&2; exit 2;; esac
  case "$v" in *[!0-9]*|'') echo "publish-clients: bad version '$v'" >&2; exit 2;; esac
  D=$WWW/dl/v$v; install -d -m 755 "$WWW/dl" "$D"
  cat > "$D/mochi-$plat.tmp"
  [ -s "$D/mochi-$plat.tmp" ] || { rm -f "$D/mochi-$plat.tmp"; echo "publish-clients: empty client" >&2; exit 1; }
  put "$D/mochi-$plat.tmp" "mochi-$plat"
  echo "published $plat client: dl/v$v/mochi-$plat"
  exit 0
fi
SRC=${1:-/srv/mochid-src}; BIN=$SRC/spec/.lake/build/bin/mochi
# The stable human bootstrap discovers the deployed protocol through dl/version.
mkdir -p "$WWW/dl"
cp "$SRC/tools/site/mochid/install-client.sh" "$WWW/dl/install.sh.tmp"
chmod 644 "$WWW/dl/install.sh.tmp"
mv -f "$WWW/dl/install.sh.tmp" "$WWW/dl/install.sh"
v=$("$BIN" version | sed -n 's/^mochi protocol \([0-9]*\)$/\1/p')
[ -n "$v" ] || { echo "publish-clients: $BIN does not say its protocol (mochi version)" >&2; exit 1; }
D=$WWW/dl/v$v; install -d -m 755 "$WWW/dl" "$D"
arch=$(uname -m)
[ "$arch" != aarch64 ] || arch=arm64
cp "$BIN" "$D/mochi-linux-$(uname -m).tmp"
generic_elf "$D/mochi-linux-$(uname -m).tmp"
put "$D/mochi-linux-$(uname -m).tmp" "mochi-linux-$arch"
# Keep the original loader and RUNPATH for the NixOS build host. Publish
# the portable ELF under the existing name for ordinary Linux clients.
nix=
case "$interp" in
  /nix/store/*)
    nix=$D/mochi-linux-$arch-nix
    cp "$BIN" "$nix.tmp"
    put "$nix.tmp" "mochi-linux-$arch-nix" ;;
esac
tar czf "$D/src.tar.gz.tmp" --exclude=.lake --exclude=.mochi --exclude=__pycache__ -C "$SRC/" .
put "$D/src.tar.gz.tmp" src.tar.gz
# clients of other platforms were built from an older build: drop them before the new head
# is written, so `mochi upgrade` there builds from this source (its check would refuse an
# older binary) until deploy.sh adds that platform's client again
dropped=
for f in "$D"/mochi-*; do
  case "$f" in *.sha256|*.m1|*.tmp|"$D/mochi-linux-$arch"|"$nix") continue;; esac
  [ -f "$f" ] || continue
  rm -f "$f.sha256" "$f.m1"
  mv -f "$f" "$D/.${f##*/}.previous"
  dropped="$dropped $(basename "$f" | sed 's/^mochi-//')"
  echo "publish-clients: dropped $(basename "$f") (an older build; deploy.sh adds it again)"
done
# the build the client says it is (deploy-from-mochi.sh stamps it; `mochi upgrade` fetches a newer one)
b=$("$BIN" version --build 2>/dev/null | sed -n 's/^\([0-9][0-9]*\)$/\1/p')
[ -n "$b" ] || b=$(cat "$SRC/.mochi/base" 2>/dev/null || true)
[ -z "$b" ] || { echo "$b" > "$D/head.tmp"; chmod 644 "$D/head.tmp"; mv -f "$D/head.tmp" "$D/head"; }
echo "$v" > "$WWW/dl/version.tmp"; chmod 644 "$WWW/dl/version.tmp"; mv -f "$WWW/dl/version.tmp" "$WWW/dl/version"
# A single atomic pointer for automatic checks. Older bootstrap clients
# still read version and head. Never advertise an unnumbered release.
case "$b" in
  ''|*[!0-9]*|0) rm -f "$WWW/dl/current" ;;
  *) printf '%s %s\n' "$v" "$b" > "$WWW/dl/current.tmp"
     chmod 644 "$WWW/dl/current.tmp"
     mv -f "$WWW/dl/current.tmp" "$WWW/dl/current" ;;
esac
echo "published protocol $v build ${b:-?}: dl/v$v/mochi-linux-$arch, dl/v$v/src.tar.gz; dl/version = $v"
# Say it as the unfinished release it is. On 2026-12-26 the darwin-arm64 client was dropped
# here, `mochi upgrade` on a Mac got a 404 for the rest of the day, and the one line above
# read like a finished publish. A dropped platform is a release that is not done yet.
if [ -n "$dropped" ]; then
  echo "publish-clients: THIS RELEASE IS INCOMPLETE -- no client for:$dropped" >&2
  echo "publish-clients: \`mochi upgrade\` on those platforms gets a 404 until each is added" >&2
  for p in $dropped; do
    echo "publish-clients:   build mochi there, then: publish-clients.sh --add $p $v < mochi" >&2
  done
fi

#!/bin/sh
# Install mochid on the box (run as root from /srv/mochid-src after `lake build mochi mochid mogi`).
# Idempotent. Seeds /srv/mochi from SEED (a directory holding .mochi) if there is no store yet.
# Projects (docs/mochid.md, "Projects"): every project in tools/site/mochid/projects gets a
# store /srv/projects/NAME (seeded from /srv/mochi-seeds/NAME/.mochi, else empty; mochi's is a
# link to /srv/mochi), a token /etc/mochid/tokens/NAME (mochi's token unless one is there), a
# daemon mochid-project@NAME (mochi keeps mochid.service), forge pages (mochi-mirror@NAME.path),
# a GitHub mirror clone /srv/mirrors/NAME with its own deploy key (mochi-github-sync@NAME.timer)
# and its Caddy routes (/etc/caddy/mochi-projects.caddy, from `mochid projects caddy`).
set -e
SRC=/srv/mochid-src; D=$SRC/tools/site/mochid; SEED=${SEED:-/srv/mochi-dogfood}
id mochi >/dev/null 2>&1 || useradd --system --create-home --home-dir /var/lib/mochi --shell /usr/sbin/nologin mochi
install -d /srv/mochid/bin
for b in mochi mochid mogi; do install -m 755 $SRC/spec/.lake/build/bin/$b /srv/mochid/bin/$b.new; mv /srv/mochid/bin/$b.new /srv/mochid/bin/$b; done
install -m 755 $D/mochi-after-land /srv/mochid/bin/mochi-after-land
install -m 755 $D/mochi-github-sync /srv/mochid/bin/mochi-github-sync
install -m 755 $D/mochid-project /srv/mochid/bin/mochid-project
install -m 644 $D/mochi-project-env /srv/mochid/bin/mochi-project-env
# the registry, checked before anything uses it
/srv/mochid/bin/mochid projects check $D/projects
install -d -m 750 -g mochi /etc/mochid /etc/mochid/tokens
install -d -m 755 "${MOCHI_MIRROR_HOLD_DIR:-/etc/mochid/mirror-hold}"
install -m 644 $D/projects /etc/mochid/projects
if [ ! -d /srv/mochi/.mochi ]; then
  install -d -o mochi -g mochi /srv/mochi
  cp -a $SEED/.mochi /srv/mochi/.mochi
fi
chown -R mochi:mochi /srv/mochi
# Existing fleet installs can forbid all mirror bootstrap during deployment.
if [ "${MOCHI_EXISTING_MIRRORS:-0}" = 1 ]; then
  test -d /srv/mochi-mirror/.git || { echo "missing existing Mochi mirror" >&2; exit 1; }
else
  if [ ! -d /srv/mochi-mirror ]; then
    git clone -q https://github.com/BasisResearch/mochi /srv/mochi-mirror
    git -C /srv/mochi-mirror remote set-url --push origin git@github.com:BasisResearch/mochi.git
  fi
  chown -R mochi:mochi /srv/mochi-mirror
  install -d -o mochi -g mochi -m 700 /var/lib/mochi/.ssh
  [ -f /var/lib/mochi/.ssh/id_ed25519 ] || runuser -u mochi -- ssh-keygen -q -t ed25519 -N '' -C 'mochid mirror' -f /var/lib/mochi/.ssh/id_ed25519
  runuser -u mochi -- sh -c 'ssh-keygen -F github.com -f /var/lib/mochi/.ssh/known_hosts >/dev/null || ssh-keyscan -t ed25519 github.com >> /var/lib/mochi/.ssh/known_hosts 2>/dev/null'
fi
chgrp mochi /var/www/mochi; chmod g+w /var/www/mochi
[ ! -f /var/www/mochi/forge.html ] || chgrp mochi /var/www/mochi/forge.html
# mochid.service too, so a deploy refreshes its flags (--hot, board C27-G) instead of keeping a stale
# unit; installing the file does not enable it (the socket mode below stays as it was)
for u in mochid.service mochid.socket mochid@.service mochid-project@.service mochi-mirror@.path mochi-mirror@.service \
    mochi-github-sync@.service mochi-github-sync@.timer; do install -m 644 "$D/$u" /etc/systemd/system/; done
# C27-R-planlane: size the base unit here, on the target box, before reload.
# A deploy calls this installer too; a temporary MemoryMax drop-in is unnecessary.
memory_max=$(sh "$D/memory-max.sh")
sed -i "s/^MemoryMax=.*/MemoryMax=$memory_max/" /etc/systemd/system/mochid.service
# C31-R-memory-max-floor: say which rule produced the number, because the 16 GiB floor
# only applies on a machine that can hold it, and an explicit share overrides both.
if [ -n "${MOCHID_MEMORY_MAX:-}" ] && [ "$memory_max" = "${MOCHID_MEMORY_MAX:-}" ]; then
  echo "mochid.service: MemoryMax=$memory_max bytes (MOCHID_MEMORY_MAX, an explicit share)"
else
  echo "mochid.service: MemoryMax=$memory_max bytes (40% MemTotal; the 16 GiB floor applies only on a box that can hold it; set MOCHID_MEMORY_MAX to give this service an explicit share of a box it shares with others)"
fi
systemctl daemon-reload
# box hygiene (board C31-R3): fleet.slice, fleet-run, fleet-check.timer
sh $SRC/tools/box/install-fleet.sh
# the daemon (switch-daemon.sh) and the per-connection socket both listen on 7878: keep whichever is enabled
systemctl is-enabled -q mochid.service 2>/dev/null || systemctl enable --now mochid.socket
# mochi's forge pages and mirror moved to the per-project units
systemctl disable --now mochi-mirror.path mochi-github-sync.timer 2>/dev/null || true
install -d /srv/projects /srv/mirrors
ln -sfn /srv/mochi /srv/projects/mochi
ln -sfn /srv/mochi-mirror /srv/mirrors/mochi
[ -f /etc/mochid/token ] || install -m 640 -g mochi /etc/caddy/mochi-token /etc/mochid/token
# The seventh field is public|private (board H12). An older mochid that does not print it
# leaves $priv empty, which reads as public -- the registry's own default.
/srv/mochid/bin/mochid projects list /etc/mochid/projects | while read -r n port store mirror repo branch priv; do
  priv=${priv:-public}
  if [ "$priv" != public ] && [ "$priv" != private ]; then
    echo "install.sh: project $n: unknown privacy '$priv'; treating as private" >&2; priv=private
  fi
  # A private project gets its OWN token, never mochi's: sharing one secret across
  # projects would make the token that protects a private store the same one every
  # public project's landings use (board H8, the lead's decision of 2026-12-18).
  if [ ! -f /etc/mochid/tokens/$n ]; then
    if [ "$priv" = private ]; then
      ( umask 027; head -c 32 /dev/urandom | base64 | tr -d '/+=' > /etc/mochid/tokens/$n )
      chgrp mochi /etc/mochid/tokens/$n; chmod 640 /etc/mochid/tokens/$n
      echo "project $n: private; a token of its own was generated"
    else
      install -m 640 -g mochi /etc/mochid/token /etc/mochid/tokens/$n
    fi
  fi
  if [ "$n" != mochi ]; then
    if [ ! -d $store/.mochi ]; then
      install -d -o mochi -g mochi $store
      if [ -d /srv/mochi-seeds/$n/.mochi ]; then cp -a /srv/mochi-seeds/$n/.mochi $store/.mochi
      else (cd $store && /srv/mochid/bin/mochi init >/dev/null); echo "project $n: a new empty store"; fi
    fi
    chown -R mochi:mochi $store
  fi
  # A private project is never mirrored to GitHub. Refused rather than ignored: a
  # registry that says both `private` and a repository is a contradiction, and a private
  # tree pushed to GitHub is not recoverable by deleting it afterwards.
  if [ "$priv" = private ] && [ "$repo" != - ]; then
    echo "install.sh: project $n is private but names the GitHub repository $repo; refusing" >&2
    exit 1
  fi
  if [ "$repo" != - ] && [ "${MOCHI_EXISTING_MIRRORS:-0}" = 1 ]; then
    test -d "$mirror/.git" || { echo "project $n: missing existing mirror" >&2; exit 1; }
  elif [ "$repo" != - ]; then
    key=/var/lib/mochi/.ssh/mirror-$n; [ "$n" != mochi ] || key=/var/lib/mochi/.ssh/id_ed25519
    [ -f $key ] || runuser -u mochi -- ssh-keygen -q -t ed25519 -N '' -C "mochid mirror $n" -f $key
    if [ ! -d $mirror/.git ]; then
      git clone -q --single-branch -b "$branch" https://github.com/$repo $mirror
      git -C $mirror remote set-url --push origin git@github.com:$repo.git
      chown -R mochi:mochi $mirror
    fi
  fi
  [ "$n" = mochi ] || systemctl enable --now mochid-project@$n.service
  # The forge pages: NOT BUILT for a private project (board H12, the lead's decision of
  # 2026-12-20). An already-enabled path unit is disabled, so marking an existing project
  # private and re-running this takes its pages out of service.
  if [ "$priv" = private ]; then
    systemctl disable --now mochi-mirror@$n.path 2>/dev/null || true
    echo "project $n: private; no forge pages (mochi-mirror@$n.path disabled)"
    # Disabling the path unit stops the rebuilds but leaves the LAST build on disk, which
    # Caddy keeps serving as static files. A project switched from public to private
    # would therefore keep publishing its whole forge. Everything removed here is derived
    # from the store and `mochi-after-land $n` rebuilds it, so this is reversible.
    . /srv/mochid/bin/mochi-project-env
    unpublish_pages "$n"
  else
    systemctl enable --now mochi-mirror@$n.path
  fi
  if [ "$repo" != - ]; then
    hold=${MOCHI_MIRROR_HOLD_DIR:-/etc/mochid/mirror-hold}/$n
    if [ -e "$hold" ] || [ -L "$hold" ]; then
      systemctl disable --now mochi-github-sync@$n.timer
      echo "project $n: GitHub mirror held by $hold; timer disabled"
    else
      systemctl enable --now mochi-github-sync@$n.timer
    fi
  fi
done
# Caddy: each project's routes, then the site (the routes are imported by the Caddyfile)
/srv/mochid/bin/mochid projects caddy /etc/mochid/projects > /etc/caddy/mochi-projects.caddy.new
cp /etc/caddy/Caddyfile /etc/caddy/Caddyfile.before-projects 2>/dev/null || true
[ -f /etc/caddy/mochi-projects.caddy ] && cp /etc/caddy/mochi-projects.caddy /etc/caddy/mochi-projects.caddy.before
mv /etc/caddy/mochi-projects.caddy.new /etc/caddy/mochi-projects.caddy
install -m 644 $D/Caddyfile /etc/caddy/Caddyfile
if caddy validate --config /etc/caddy/Caddyfile --adapter caddyfile >/dev/null 2>&1; then
  systemctl reload caddy
else
  echo "install.sh: the new Caddy config does not validate; the previous one is kept" >&2
  cp /etc/caddy/Caddyfile.before-projects /etc/caddy/Caddyfile
  [ -f /etc/caddy/mochi-projects.caddy.before ] && cp /etc/caddy/mochi-projects.caddy.before /etc/caddy/mochi-projects.caddy
fi
# the forge page now comes from the canonical store, not from an import of GitHub's main
systemctl disable --now mochi-forge.timer 2>/dev/null || true
# the check of spec/'s pinned statements, on its own so it never stops an install (a deploy runs
# it last itself and sets MOCHI_STATEMENTS_LATER)
[ -n "$MOCHI_STATEMENTS_LATER" ] || sh $D/install-statements.sh || echo "install.sh: the statement check did not install (install-statements.sh)" >&2
[ -n "$MOCHI_STATEMENTS_LATER" ] || sh $D/install-lean-versions.sh || echo "install.sh: the nightly Lean-version check did not install (install-lean-versions.sh)" >&2
[ -n "$MOCHI_STATEMENTS_LATER" ] || sh $D/install-build-cache.sh || echo "install.sh: the build-cache fill did not install (install-build-cache.sh)" >&2

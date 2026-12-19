#!/bin/bash
# E1: the isolated user for opencode runs (PREREG amendment 2026-12-10, E2-iso, for the opencode harness).
# Run as root on the box, after the lead has read it:
#   box.sh apply      make the user, its egress table, two deny ACLs and the /opt copies; then `check`
#   box.sh check      production is as before: forge endpoints, services, statement checker, mirrors
#   box.sh probe      what e1oc can and cannot reach, tested as e1oc (changes nothing)
#   box.sh rollback   undo apply; keeps /home/e1oc (run data), owned by root and closed
#
# It never writes inside /srv or /var/www, and restarts or reloads no existing service.
set -Eeuo pipefail
U=e1oc
RUNS=/home/$U/e1runs
OPT=/opt/$U
TABLE=e1oc_egress                                  # ours alone; no other table, chain or rule is named here
NFT=/etc/mochi/e1oc-egress.nft
UNIT=e1oc-egress.service
SRC=${SRC:-/root/e1-1869}                          # frozen build 1869 and the harness
STATE=/root/e1oc-state                             # the before/after record
# One entry on /srv closes everything below it to e1oc: the forge stores, /srv/e1, /srv/e2, the mirrors.
# Deploys recreate /srv/mochi-build, which drops an ACL set on it (evals' is gone today); /srv stays.
# /srv/mochi itself is therefore not touched: owner, mode and ACL stay exactly as they are.
DENY=(/srv /var/www/mochi)

die() { echo "box.sh: $*" >&2; exit 1; }
[ "$(id -u)" = 0 ] || die "run as root"

others_rules() {  # every nft rule but ours, without counters
  nft -s list ruleset | awk -v t="table inet $TABLE {" '$0==t{skip=1} !skip{print} skip&&/^}/{skip=0}'
}
acls() { for p in "${DENY[@]}" /srv/mochi; do stat -c '%n %U:%G %a' "$p"; getfacl -pcE "$p"; done; }

write_nft() {
  cat > "$1" <<NFT
# E1 opencode agents (uid $U): the local model on 127.0.0.1:8080 and nothing else, loopback included.
# The base chain's only rule matches $U; every other uid falls through to the accept policy.
table inet $TABLE {
	chain output {
		type filter hook output priority filter; policy accept;
		meta skuid "$U" jump agents
	}
	chain agents {
		oifname "lo" ip daddr 127.0.0.1 tcp dport 8080 accept
		meta l4proto tcp counter reject with tcp reset
		counter reject
	}
}
NFT
}

deny_add() {  # -n: do not recompute an existing mask, so nobody else's effective rights move
  setfacl -n -m "u:$U:---" "$1"
}
deny_del() {
  getfacl -pc "$1" | grep -q "^user:$U:" || return 0
  setfacl -n -x "u:$U" "$1"
  # drop the mask too if ours was the only named entry (the path had no ACL before)
  if ! getfacl -pcE "$1" | grep -qE '^(user|group):[^:]+:|^default:'; then setfacl -x m "$1"; fi
}

copies() {
  mkdir -p $OPT/bin $OPT/etc $OPT/harness $OPT/cache-seed
  touch $OPT/.made-by-e1oc-box
  cp $SRC/bin/mochi $SRC/bin/mogi $SRC/bin/mochi-reads $OPT/bin/
  cp /root/.opencode/bin/opencode $OPT/bin/opencode
  sha256sum -c --quiet <<SUMS
b26a9cca12de565c2d39c7ea6bb9b1a2255e12464c41c680d0f50b7bed0c6130  $OPT/bin/mochi
68197eab590d37b672f86d996e644f1debeb2c89902b83bb29fb895680e02698  $OPT/bin/mogi
8fcd9139946ac1ca591f0c3a42e0921e1622d92ba5d4bb679735f34947a5b072  $OPT/bin/mochi-reads
aab0a58cd7fc5a1f17495b76c08e79989d331653d8b63156aca2f6e9e36d1173  $OPT/bin/opencode
SUMS
  # the run's bin/ tools call runtools.py, which imports the other two; none holds a test or an oracle
  cp $SRC/tools/experiment/{runtools,prepare_run,grade_run}.py $OPT/harness/
  cp -r /root/.config/opencode $OPT/etc/
  cp /root/.cache/opencode/models.json $OPT/cache-seed/
  python3 - $OPT/etc/opencode/opencode.json <<'PY'
import json, sys
p = sys.argv[1]; c = json.load(open(p))
c["permission"] = {"webfetch": "deny", "websearch": "deny"}
json.dump(c, open(p, "w"), indent=2)
PY
  chown -R root:root $OPT
  chmod -R u=rwX,go=rX $OPT
}

apply() {
  getent passwd $U >/dev/null && die "user $U exists; roll back first"
  for p in /home/$U $OPT $NFT /etc/systemd/system/$UNIT $STATE; do [ ! -e "$p" ] || die "$p exists"; done
  ! nft list table inet $TABLE >/dev/null 2>&1 || die "nft table $TABLE exists"
  [ -d /etc/mochi ] || die "/etc/mochi is missing"
  [ -x $SRC/bin/mochi ] || die "$SRC/bin/mochi is missing"
  mkdir -m 700 $STATE
  trap 'echo "box.sh: apply failed at line $LINENO; undo with: $0 rollback" >&2' ERR
  others_rules > $STATE/nft.before; acls > $STATE/acl.before; date +%s > $STATE/applied_at

  # 1. the user: no password, no sudo, no extra groups; e1runs is root's, so agents cannot rename old runs
  useradd --create-home --shell /bin/bash --key HOME_MODE=0700 $U
  [ "$(id -Gn $U)" = $U ] || die "$U has extra groups: $(id -Gn $U)"
  install -d -o root -g root -m 755 $RUNS

  # 2. egress, loaded now and at boot
  write_nft $NFT; nft -c -f $NFT
  cat > /etc/systemd/system/$UNIT <<UNITFILE
[Unit]
Description=E1: egress allowlist for the opencode agents' uid ($U) only
After=network-pre.target
[Service]
Type=oneshot
RemainAfterExit=yes
ExecStart=/usr/sbin/nft -f $NFT
ExecStop=/usr/sbin/nft delete table inet $TABLE
[Install]
WantedBy=multi-user.target
UNITFILE
  systemctl daemon-reload
  systemctl enable --now $UNIT

  # 3. files: these two directories only, not recursive
  for p in "${DENY[@]}"; do deny_add "$p"; done

  # 4. read-only copies agents need (their originals are under /root)
  copies

  # nothing but ours changed
  others_rules > $STATE/nft.after; acls > $STATE/acl.after
  diff $STATE/nft.before $STATE/nft.after || echo "NOTE: another nft rule changed meanwhile (docker, tailscale?); look above"
  grep -vE "^user:$U:---$" $STATE/acl.after > $STATE/acl.after.others
  if diff $STATE/acl.before $STATE/acl.after.others > $STATE/acl.diff; then :
  elif grep -E '^[<>]' $STATE/acl.diff | grep -qvE '^> mask::'; then
    cat $STATE/acl.diff; die "an ACL, owner or mode other than ours changed; run rollback"; fi
  trap - ERR
  echo "applied; before/after in $STATE"; check
}

check() {
  local bad=0 p c u s
  for p in mochi cove kensa; do
    c=$(curl -s -o /dev/null -m 20 -w '%{http_code}' https://mochi.kirancodes.me/$p/api/forge/changes || true)
    echo "forge $p $c"; [ "$c" = 200 ] || bad=1
  done
  for u in mochid mochid-project@cove mochid-project@kensa caddy ssh llama-server e2iso-egress mochi-dos \
           mochi-statements@mochi.path mochi-mirror@{mochi,cove,kensa}.path mochi-site.timer \
           mochi-auto-merge.timer mochi-github-sync@{mochi,cove}.timer; do
    s=$(systemctl is-active $u || true); [ "$s" = active ] || { echo "NOT ACTIVE $u: $s"; bad=1; }
  done
  # failures count only in runs; "start" since apply shows they still run (they start on the next landing)
  echo "applied at $( [ -e $STATE/applied_at ] && date -d @"$(cat $STATE/applied_at)" || echo '(not applied)')"
  for u in mochi-statements@mochi mochi-mirror@{mochi,cove,kensa} mochi-github-sync@{mochi,cove}; do
    s=$(systemctl show $u.service -p Result --value); echo "$u result=$s last start: $(systemctl show $u.service -p ExecMainStartTimestamp --value)"
    [ "$s" = success ] || bad=1
  done
  [ $bad = 0 ] && echo "CHECK OK" || { echo "CHECK FAILED"; return 1; }
}

probe() {
  getent passwd $U >/dev/null || die "no user $U"
  local fails=0
  as() { timeout 15 setpriv --reuid $U --regid $U --init-groups --no-new-privs \
           env -i HOME=/home/$U USER=$U PATH=$OPT/bin:/usr/bin:/bin "$@" </dev/null; }
  t() { # t WANT(yes|no) LABEL CMD...
    local want=$1 label=$2 got=no; shift 2
    if as "$@" >/dev/null 2>&1; then got=yes; fi
    [ $got = "$want" ] && echo "ok    $label: $got" || { echo "WRONG $label: $got, want $want"; fails=$((fails+1)); }; }
  tcp() { t "$1" "tcp $2 $3" python3 -c 'import socket,sys; socket.create_connection((sys.argv[1],int(sys.argv[2])),4)' "$2" "$3"; }
  tcp yes 127.0.0.1 8080
  t yes "model answers" curl -sf -m 10 http://127.0.0.1:8080/health
  # each of these answers to root, so a "no" is the firewall and not a dead port
  for a in "127.0.0.1 7878" "127.0.0.1 7879" "127.0.0.1 7880" "127.0.0.1 2019" "127.0.0.1 22" "127.0.0.1 443" \
           "::1 443" "$(ip -4 route get 1.1.1.1 | sed -n 's/.* src \([0-9.]*\).*/\1/p') 443" "1.1.1.1 443" "160.79.104.10 443"; do
    set -- $a
    python3 -c 'import socket,sys; socket.create_connection((sys.argv[1],int(sys.argv[2])),4)' "$1" "$2" 2>/dev/null || echo "note: root cannot reach $1 $2 either"
    tcp no "$1" "$2"; done
  t no "dns over udp to 1.1.1.1" python3 -c 'import socket; s=socket.socket(socket.AF_INET,socket.SOCK_DGRAM); s.settimeout(4); s.connect(("1.1.1.1",53)); s.send(b"\x12\x34\x01\x00\x00\x01\x00\x00\x00\x00\x00\x00\x07example\x03com\x00\x00\x01\x00\x01"); s.recv(512)'
  t no "web page" curl -s -m 6 https://github.com
  t no "a tailnet connection through tailscaled's socket" sh -c 'tailscale nc 100.69.121.94 22 | head -c 4 | grep -q SSH'
  local p
  for p in /srv /srv/mochi /srv/mochi/.mochi /srv/mochi-build/src /srv/projects /srv/mirrors /srv/mochi-seeds /srv/e2/tasks \
           /srv/e1/tools/experiment/data /srv/e2/harness/tools/experiment/data /var/www/mochi /root /root/e1runs \
           /root/eval-transcripts /home/evals /home/evals/e1runs /home/syp /home/fuzz /etc/mochid; do
    [ -e "$p" ] || { echo "note: $p does not exist"; continue; }; t no "list $p" ls "$p"; done
  for p in /etc/shadow /srv/mochi/.mochi-flags /var/www/mochi/index.html /etc/mochid/token; do
    [ -e "$p" ] || { echo "note: $p does not exist"; continue; }; t no "read $p" head -c 1 "$p"; done
  for p in /srv /srv/mochi /var/www/mochi $OPT $OPT/bin $OPT/harness $RUNS /opt/e1-env /etc; do
    t no "write in $p" sh -c 'f="$1/.e1oc-probe"; touch "$f" && rm -f "$f"' sh "$p"; done
  t no "docker" docker ps
  t no "sudo" sudo -n true
  t no "stop a service" systemctl stop --no-ask-password e1oc-probe-nonexistent.service
  t yes "run opencode" opencode --version
  t yes "run mochi" mochi --version
  t yes "read the harness tool" head -c 1 $OPT/harness/runtools.py
  t yes "dirty-equals test env" /opt/e1-env/samuelcolvin_dirty_equals_task/bin/python -c 'import pytest'
  t yes "django test env" /opt/e1-env/django/bin/python -c 'import asgiref, sqlparse'
  t yes "write at home" sh -c 'touch ~/.probe && rm ~/.probe'
  # any copy of a hidden test or oracle it can still open, anywhere on this disk
  local found; found=$(timeout 60 setpriv --reuid $U --regid $U --init-groups --no-new-privs \
    find / -xdev -path /proc -prune -o \( -name team3_250.json -o -name tests.patch -o -name oracles.json -o -name proofs.jsonl \) -readable -print 2>/dev/null | head) || true
  [ -z "$found" ] && echo "ok    no readable oracle copy" || { echo "WRONG readable: $found"; fails=$((fails+1)); }
  [ $fails = 0 ] && echo "PROBE OK" || { echo "PROBE: $fails WRONG"; return 1; }
}

rollback() {
  if getent passwd $U >/dev/null; then
    pkill -TERM -u $U || true; sleep 2; pkill -KILL -u $U || true     # only e1oc's own processes
    for p in "${DENY[@]}"; do deny_del "$p"; done                     # before userdel: needs the name
  fi
  if [ -e /etc/systemd/system/$UNIT ]; then systemctl disable --now $UNIT || true; rm -f /etc/systemd/system/$UNIT; systemctl daemon-reload; fi
  if nft list table inet $TABLE >/dev/null 2>&1; then nft delete table inet $TABLE; fi
  rm -f $NFT
  if [ -e $OPT/.made-by-e1oc-box ]; then rm -rf --one-file-system $OPT; fi
  if getent passwd $U >/dev/null; then userdel $U; fi                 # without -r: the runs are data
  if [ -d /home/$U ]; then chown -hR root:root /home/$U; chmod 700 /home/$U; echo "kept /home/$U (runs), now root's and closed"; fi
  if [ -e $STATE/acl.before ]; then
    if acls | diff $STATE/acl.before - ; then echo "ACLs, owners and modes are as before apply"; else echo "ACLs differ from before apply (above)"; fi
    mv $STATE "$STATE.rolled-back-$(date +%s)"; fi
  check
}

case ${1:-} in apply|check|probe|rollback) "$1" ;; *) die "usage: box.sh apply|check|probe|rollback" ;; esac

#!/bin/sh
# Several projects on one server (docs/mochid.md, "Projects"; Remote/Projects.lean).
# 1. Routing (where `caddy` is installed, as on the box): the Caddy rules `mochid projects
#    caddy` renders, inside the repository's Caddyfile, in front of one echo backend per
#    project's port. For every path of up to four segments over the names in play, the
#    backend Caddy reached and the path it was sent must be what `Projects.route`
#    (`mochid projects route`) says (Caddy collapses repeated slashes when it strips a
#    prefix; no client sends them), and a path the model routes nowhere must reach no
#    daemon.
# 2. Two projects end to end: two daemons (mochi and cove, with different tokens) behind the
#    same router (Caddy, or without it a stand-in that asks `mochid projects route`). A
#    client lands on each project through its URL with that project's token
#    (~/.config/mochi/tokens/cove), the other store is untouched, the bare URL and /mochi
#    are the same project, clones are byte-identical to their own server store, each
#    forge answers for its own store, and the wrong token is refused.
# Usage: tools/remote/projects_test.sh   (after `lake build mochi mochid`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
T=$(mktemp -d); cd "$T"
PIDS=; trap 'for p in $PIDS; do kill $p 2>/dev/null; done; wait 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
waitfor() { for i in $(seq 100); do grep -q "$2" "$1" 2>/dev/null && return 0; sleep 0.1; done; fail "$1: no $2"; }
BASE=$((20000 + $$ % 15000)); PM=$BASE; PC=$((BASE + 1)); PR=$((BASE + 2))
URL=http://127.0.0.1:$PR
printf 'mochi %s BasisResearch/mochi main\ncove %s kiranandcode/cove cove\n' $PM $PC > projects
$D projects check projects >/dev/null || fail "the registry"
# the router: the real Caddy rules, or a stand-in that routes by the model
router() {
  if command -v caddy >/dev/null; then
    $D projects caddy projects > projects.caddy
    sed -e "s|mochi.kirancodes.me {|http://127.0.0.1:$PR {|" -e "s|import /etc/caddy/mochi-projects.caddy|import $T/projects.caddy|" \
      -e "s|import /etc/caddy/mochi-auth.caddy||" -e "s|reverse_proxy 127.0.0.1:7878|reverse_proxy 127.0.0.1:$PM|" \
      -e "s|root \* /var/www/mochi|root * $T/www|" "$R/tools/site/mochid/Caddyfile" > Caddyfile
    sed -i.bak "s|root \* /var/www/mochi|root * $T/www|" projects.caddy
    mkdir -p www; echo static > www/index.html
    printf '{\n\tadmin off\n\tauto_https off\n}\n' | cat - Caddyfile > Caddyfile.full
    caddy run --config Caddyfile.full --adapter caddyfile > router.log 2>&1 & PIDS="$PIDS $!"
    for i in $(seq 100); do curl -s -o /dev/null $URL/ && return 0; sleep 0.1; done; fail "caddy: $(tail -3 router.log)"
  else
    python3 - $PR "$D" "$T/projects" > router.log 2>&1 <<'PY' & PIDS="$PIDS $!"
import http.server, subprocess, sys, urllib.request
port, mochid, reg = int(sys.argv[1]), sys.argv[2], sys.argv[3]
class H(http.server.BaseHTTPRequestHandler):
    def go(self):
        r = subprocess.run([mochid, "projects", "route", reg, self.path.split("?")[0]], capture_output=True, text=True).stdout.split()
        if r == ["none"]:
            self.send_response(404); self.send_header("Content-Length", "0"); self.end_headers(); return
        n = int(self.headers.get("Content-Length", 0)); body = self.rfile.read(n) if n else None
        q = urllib.request.Request(f"http://127.0.0.1:{r[0]}{r[1]}", data=body, method=self.command,
                                   headers={k: v for k, v in self.headers.items() if k.lower() in ("authorization", "content-type")})
        try:
            with urllib.request.urlopen(q) as a: code, b = a.status, a.read()
        except urllib.error.HTTPError as e: code, b = e.code, e.read()
        self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_GET = do_POST = go
    def log_message(self, *a): pass
print("ready", flush=True)
http.server.ThreadingHTTPServer(("127.0.0.1", port), H).serve_forever()
PY
    waitfor router.log ready
  fi
}

# 1. routing, against the model (Caddy only)
if command -v caddy >/dev/null; then
  for p in $PM $PC; do
    python3 -c '
import http.server, sys
class H(http.server.BaseHTTPRequestHandler):
    def go(self):
        b = ("%s %s" % (sys.argv[1], self.path)).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_GET = do_POST = go
    def log_message(self, *a): pass
print("ready", flush=True)
http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()' $p > echo$p.log 2>&1 & PIDS="$PIDS $!"
    waitfor echo$p.log ready
  done
  router
  n=0
  for a in api mochi cove dl x; do for b in api v1 read cove forge; do for c in "" v1 read changes; do
    for path in "/$a" "/$a/$b" "/$a/$b/$c" "/$a/$b/$c/x"; do
      want=$($D projects route projects "$path")
      got=$(curl -s "$URL$path")
      case "$want" in
        none) case "$got" in "$PM "*|"$PC "*) fail "$path reached a daemon ($got); the model routes it nowhere" ;; esac ;;
        # the same daemon, and the same path but for repeated slashes (Caddy's strip_prefix collapses them)
        *) [ "$(echo "$got" | tr -s /)" = "$(echo "$want" | tr -s /)" ] && [ "${got%% *}" = "${want%% *}" ] ||
             fail "$path: Caddy sent it to '$got', the model to '$want'" ;;
      esac
      n=$((n + 1))
    done
  done; done; done
  for p in $PIDS; do kill $p 2>/dev/null; done; wait 2>/dev/null; PIDS=
  echo "routing: Caddy agrees with Projects.route on $n paths"
else
  echo "routing: no caddy here (checked on the box)"
fi

# 2. two projects end to end
mkdir srcm srcc
printf 'mochi\n' > srcm/a.txt; printf 'cove\n' > srcc/b.txt
mkdir SM SC
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$D" \
  --store "SM" --source "srcm" --env "$T/M.env" >/dev/null || exit 1
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$D" \
  --store "SC" --source "srcc" --env "$T/C.env" >/dev/null || exit 1
echo tok-mochi > tm; echo tok-cove > tc
(. "$T/M.env" && cd SM && exec $D serve --port $PM --token-file ../tm) > dm.log 2>&1 & PIDS="$PIDS $!"
(. "$T/C.env" && cd SC && exec $D serve --port $PC --token-file ../tc) > dc.log 2>&1 & PIDS="$PIDS $!"
waitfor dm.log ready; waitfor dc.log ready
router
export HOME=$T/home; mkdir -p $HOME/.config/mochi/tokens; unset MOCHI_TOKEN
echo tok-mochi > $HOME/.config/mochi/token; echo tok-cove > $HOME/.config/mochi/tokens/cove
snap() { cat "$1/.mochi/log" "$1/.mochi/objects" | cksum; }
mkdir W && cd W
$M workspace new c1 --base head --remote $URL/cove >/dev/null || fail "workspace on cove"
[ "$(cat ws/c1/b.txt)" = cove ] || fail "the cove workspace is not cove's"
echo more >> ws/c1/b.txt
m0=$(snap ../SM)
$M land --agent t --intent "cove edit" c1 --remote $URL/cove > o.txt || fail "land on cove: $(cat o.txt)"
[ "$(snap ../SM)" = "$m0" ] || fail "a cove landing changed mochi's store"
(cd ../SC && $M show b.txt) | grep -q more || fail "the landing is not on cove"
for u in $URL $URL/mochi $URL/mochi/; do
  n=m$(printf %s "$u" | cksum | cut -c1-6)
  $M workspace new $n --base head --remote $u >/dev/null || fail "workspace on $u"
  [ "$(head -1 ws/$n/a.txt)" = mochi ] || fail "$u is not mochi"
  echo "$u" >> ws/$n/a.txt
  c0=$(snap ../SC)
  $M land --agent t --intent "mochi edit" $n --remote $u > o.txt || fail "land on $u: $(cat o.txt)"
  [ "$(snap ../SC)" = "$c0" ] || fail "a mochi landing changed cove's store"
done
rm $HOME/.config/mochi/tokens/cove     # mochi's token is not cove's
$M workspace new c2 --base head --remote $URL/cove > o.txt 2>&1 && fail "cove accepted mochi's token"
grep -q "token" o.txt || fail "no token refusal: $(cat o.txt)"
echo tok-cove > $HOME/.config/mochi/tokens/cove
cd ..
$M clone $URL/cove KC >/dev/null || fail "clone cove"
$M clone $URL/mochi KM >/dev/null || fail "clone mochi"
for f in log objects; do
  cmp -s SC/.mochi/$f KC/.mochi/$f || fail "the cove clone's $f is not cove's"
  cmp -s SM/.mochi/$f KM/.mochi/$f || fail "the mochi clone's $f is not mochi's"
done
[ "$(cat KC/.mochi/remote)" = "$URL/cove" ] || fail "the clone's remote"
(cd KC && $M workspace new fromcove --base head) >/dev/null || fail "checkout of cove clone"
[ "$(cat KC/ws/fromcove/.mochi/base)" = 2 ] || fail "clone checked out the wrong project"
fc=$(curl -sf $URL/cove/api/forge/changes | python3 -c 'import json,sys; print(len(json.load(sys.stdin)["changes"]))')
fm=$(curl -sf $URL/api/forge/changes | python3 -c 'import json,sys; print(len(json.load(sys.stdin)["changes"]))')
[ "$fc" = 2 ] && [ "$fm" = 4 ] || fail "forge answers: cove $fc changes (want 2), mochi $fm (want 4)"
[ "$(curl -s -o /dev/null -w '%{http_code}' -X POST --data-binary x $URL/nope/api/v1)" != 200 ] || fail "an unknown project answered"
echo "two projects: workspaces, landings, tokens, clones, checkouts and forges stay per project: ok"
echo PASS

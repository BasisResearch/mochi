#!/bin/sh
# EVERY project is launched hot (board H16, the lead's decision of 2026-12-20), and a
# private one also gets --private (board H12).
#
# This gate used to assert the opposite for an unknown project: `cove|kensa` were hot and
# anything else was not. That is what made a newly imported project unable to land at all
# -- without --hot its landings replay the history and exceed the per-landing cap (8.3 GB
# to plan a one-line edit, measured in coord/H15-framework-measurements.md, against 78 MB
# with it). --hot does not assert the hot plan is right; it permits the hot path WHEN THE
# RUNTIME CHECKERS PASS (`planOnG`, `gateOn`), and those run per request whatever the
# project is called, so a store whose provenance does not hold still takes the old route.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
python3 - "$ROOT" <<'PY'
from pathlib import Path
import json,os,subprocess,sys,tempfile
root=Path(sys.argv[1])
with tempfile.TemporaryDirectory(prefix='mochi-project-hot-') as tmp:
 p=Path(tmp);b=p/'bin';b.mkdir();store=p/'store';store.mkdir()
 (b/'mochi-project-env').write_bytes((root/'tools/site/mochid/mochi-project-env').read_bytes())
 # The seventh field is public|private; `pub` has none at all, which must read as public.
 rows=('cove 7901 %s /mirror private/repo main public\n'
       'unknown 7902 %s /mirror private/repo main public\n'
       'notes 7903 %s /mirror - main private\n'
       'pub 7904 %s /mirror private/repo main\n'
       'dashboard 7905 %s /mirror private/repo main public\n') % (store,store,store,store,store)
 stub=b/'mochid';stub.write_text('#!'+sys.executable+'\nimport json,sys\na=sys.argv[1:]\nif a[:2]==["projects","list"]:\n sys.stdout.write("""'+rows+'""")\nelse: print(json.dumps(a))\n');stub.chmod(0o755)
 env=dict(os.environ,MOCHI_BIN_DIR=str(b),MOCHI_PROJECTS=str(p/'projects'))
 cases=[('cove','7901',['--hot']),
        ('unknown','7902',['--hot']),          # the change: no longer bare
        ('notes','7903',['--hot','--private']),
        ('pub','7904',['--hot']),              # a row with no seventh field is public
        # --footprint is a SEPARATE axis from --hot and 2017 measured it: dashboard served
        # from the mapped files peaked at 247 MB instead of 529. H16 was written before
        # 2017, so copying it wholesale would have dropped this -- hence a case for it.
        ('dashboard','7905',['--hot','--footprint'])]
 for name,port,flags in cases:
  q=subprocess.run(['sh',str(root/'tools/site/mochid/mochid-project'),name],env=env,capture_output=True,text=True,check=True)
  expected=['serve','--port',port,'--token-file','/etc/mochid/tokens/'+name]+flags
  assert json.loads(q.stdout)==expected,(name,q.stdout,q.stderr)
print('PASS: every project is hot; dashboard keeps --footprint; a private one also gets --private; a missing field is public')
PY

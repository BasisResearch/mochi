#!/bin/sh
# Every project is launched with the same options; a private one also gets --private (H12).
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
 cases=[('cove','7901',[]),('unknown','7902',[]),('notes','7903',['--private']),('pub','7904',[]),('dashboard','7905',[])]
 for name,port,flags in cases:
  q=subprocess.run(['sh',str(root/'tools/site/mochid/mochid-project'),name],env=env,capture_output=True,text=True,check=True)
  expected=['serve','--port',port,'--token-file','/etc/mochid/tokens/'+name]+flags
  assert json.loads(q.stdout)==expected,(name,q.stdout,q.stderr)
print('PASS: every project gets the same options; a private one also gets --private')
PY

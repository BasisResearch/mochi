#!/bin/sh
# Cove is a provenance-verified import (C27-G); unknown stores remain non-hot.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
python3 - "$ROOT" <<'PY'
from pathlib import Path
import json,os,subprocess,sys,tempfile
root=Path(sys.argv[1])
with tempfile.TemporaryDirectory(prefix='mochi-project-hot-') as tmp:
 p=Path(tmp);b=p/'bin';b.mkdir();store=p/'store';store.mkdir()
 (b/'mochi-project-env').write_bytes((root/'tools/site/mochid/mochi-project-env').read_bytes())
 stub=b/'mochid';stub.write_text('#!'+sys.executable+'\nimport json,sys\na=sys.argv[1:]\nif a[:2]==["projects","list"]:\n print("cove 7901 '+str(store)+' /mirror private/repo main")\n print("unknown 7902 '+str(store)+' /mirror private/repo main")\nelse: print(json.dumps(a))\n');stub.chmod(0o755)
 env=dict(os.environ,MOCHI_BIN_DIR=str(b),MOCHI_PROJECTS=str(p/'projects'))
 for name,port,hot in [('cove','7901',True),('unknown','7902',False)]:
  q=subprocess.run(['sh',str(root/'tools/site/mochid/mochid-project'),name],env=env,capture_output=True,text=True,check=True)
  expected=['serve','--port',port,'--token-file','/etc/mochid/tokens/'+name]+(['--hot'] if hot else [])
  assert json.loads(q.stdout)==expected,(name,q.stdout,q.stderr)
print('PASS: Cove hot launcher; unknown project unchanged')
PY

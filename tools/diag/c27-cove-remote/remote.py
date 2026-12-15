#!/usr/bin/env python3
"""End-to-end public internet clone with curl phase timings; macOS/Linux.
Read-only remote operation. OUT must be a new private directory.
No request headers, credentials or response content are printed.
"""
import argparse, hashlib, json, os, pathlib, resource, shutil, subprocess, sys, time
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--client',type=pathlib.Path,required=True)
ap.add_argument('--out',type=pathlib.Path,required=True)
ap.add_argument('--url',default='https://mochi.kirancodes.me/cove')
ap.add_argument('--no-compression',action='store_true',help='control arm: remove curl --compressed, using the same client')
a=ap.parse_args();a.client=a.client.resolve();a.out=a.out.resolve()
assert not a.out.exists();a.out.mkdir(parents=True)
real=shutil.which('curl')
if real is None: ap.error('curl is required')
d=a.out/'bin';d.mkdir()
# Record every request, not just the last one. %{stderr} also works on the
# older curl shipped with macOS; %output{...} requires curl 8.3 or newer.
# Do not log request arguments, headers, bodies, or credentials.
p=d/'curl';p.write_text('#!'+sys.executable+'\n'+'''
import json,pathlib,subprocess,sys,uuid
real=REAL
out=pathlib.Path(OUT)
no_compression=NO_COMPRESSION
args=[x for x in sys.argv[1:] if not (no_compression and x=='--compressed')]
marker=b'\\nMOCHI_CURL_PHASES '
child=subprocess.run([real]+args+['--write-out','%{stderr}\\nMOCHI_CURL_PHASES %{json}\\n'],stderr=subprocess.PIPE)
before,sep,after=child.stderr.rpartition(marker)
if sep:
    try:
        raw=json.loads(after)
        keys=['size_download','size_upload','time_namelookup','time_connect',
              'time_appconnect','time_starttransfer','time_total','speed_download',
              'num_connects','num_redirects','http_version','http_code']
        record={k:raw.get(k) for k in keys}
        record['requested_compression']='--compressed' in args
        (out/('wire-'+uuid.uuid4().hex+'.json')).write_text(json.dumps(record)+'\\n')
        sys.stderr.buffer.write(before)
    except (ValueError,OSError):
        sys.stderr.buffer.write(before+b'\\nprobe: could not record curl phases\\n')
else:
    sys.stderr.buffer.write(child.stderr)
sys.exit(child.returncode)
'''.replace('real=REAL','real='+repr(real)).replace('pathlib.Path(OUT)','pathlib.Path('+repr(str(a.out))+')').replace('no_compression=NO_COMPRESSION','no_compression='+repr(a.no_compression)));p.chmod(0o755)
env=os.environ.copy();env.update(PATH=str(d)+':'+env['PATH'],MOCHI_AUTO_UPGRADE='0',LEAN_NUM_THREADS='6')
start=time.monotonic()
with (a.out/'clone.log').open('wb') as f:
    # A fresh neutral working directory avoids inheriting the calling
    # workspace's store lock when the client changes into the clone target.
    p=subprocess.run([str(a.client),'clone',a.url,str(a.out/'clone')],cwd=a.out,env=env,stdout=f,stderr=subprocess.STDOUT)
wall=time.monotonic()-start;usage=resource.getrusage(resource.RUSAGE_CHILDREN)
requests=[json.loads(f.read_text()) for f in sorted(a.out.glob('wire-*.json'))]
wire_s=sum(r.get('time_total') or 0 for r in requests)
result=dict(url=a.url,platform=sys.platform,compression_disabled_by_probe=a.no_compression,client_sha256=hashlib.sha256(a.client.read_bytes()).hexdigest(),wall_s=wall,
    user_s=usage.ru_utime,system_s=usage.ru_stime,
    client_peak_mib=usage.ru_maxrss/(1048576 if sys.platform=='darwin' else 1024),exit=p.returncode,
    request_count=len(requests),connection_count=sum(r.get('num_connects') or 0 for r in requests),
    wire_s=wire_s,non_curl_wall_s=wall-wire_s,requests=requests)
if len(requests)==1: result['wire']=requests[0]
if p.returncode==0:
    result['canonical_sha256']={n:hashlib.sha256((a.out/'clone/.mochi'/n).read_bytes()).hexdigest() for n in ['objects','log']}
(a.out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
if not requests:
    print('probe: no curl phase records; inspect clone.log (curl 7.70+ required)',file=sys.stderr)
sys.exit(p.returncode if p.returncode else (0 if requests else 1))

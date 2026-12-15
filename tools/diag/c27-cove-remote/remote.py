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
a=ap.parse_args();a.client=a.client.resolve();a.out=a.out.resolve()
assert not a.out.exists();a.out.mkdir(parents=True)
real=shutil.which('curl');d=a.out/'bin';d.mkdir()
p=d/'curl';p.write_text('#!'+sys.executable+'\nimport subprocess,sys\nsys.exit(subprocess.call('+repr([real])+ '+sys.argv[1:]+'+repr(['--write-out','%output{'+str(a.out/'wire.json')+'}%{json}'])+'))\n');p.chmod(0o755)
env=os.environ.copy();env.update(PATH=str(d)+':'+env['PATH'],MOCHI_AUTO_UPGRADE='0',LEAN_NUM_THREADS='6')
start=time.monotonic()
with (a.out/'clone.log').open('wb') as f:
    p=subprocess.run([str(a.client),'clone',a.url,str(a.out/'clone')],env=env,stdout=f,stderr=subprocess.STDOUT)
wall=time.monotonic()-start;usage=resource.getrusage(resource.RUSAGE_CHILDREN)
wire=json.loads((a.out/'wire.json').read_text())
result=dict(url=a.url,client_sha256=hashlib.sha256(a.client.read_bytes()).hexdigest(),wall_s=wall,
    user_s=usage.ru_utime,system_s=usage.ru_stime,
    client_peak_mib=usage.ru_maxrss/(1048576 if sys.platform=='darwin' else 1024),exit=p.returncode,
    wire={k:wire.get(k) for k in ['size_download','size_upload','time_namelookup','time_connect','time_appconnect','time_starttransfer','time_total','speed_download','num_connects','http_version']})
if p.returncode==0:
    result['canonical_sha256']={n:hashlib.sha256((a.out/'clone/.mochi'/n).read_bytes()).hexdigest() for n in ['objects','log']}
(a.out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2));sys.exit(p.returncode)

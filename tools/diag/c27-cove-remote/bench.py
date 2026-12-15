#!/usr/bin/env python3
"""Clone through the real Caddy config into an owned copy; optional shaped link.
The actual public internet arm is recorded separately. No production writes.
"""
import argparse, hashlib, json, os, pathlib, re, shutil, signal, socket, subprocess, time

def port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0)); return s.getsockname()[1]

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['client','daemon','caddy','fixture','config','out']: ap.add_argument('--'+k,type=pathlib.Path,required=True)
    ap.add_argument('--rate',default=''); a=ap.parse_args()
    for k in ['client','daemon','caddy','fixture','config','out']:setattr(a,k,getattr(a,k).resolve())
    assert not a.out.exists();a.out.mkdir(parents=True)
    store=a.out/'store';(store/'.mochi').mkdir(parents=True)
    for n in ['objects','log']:shutil.copy2(a.fixture/'.mochi'/n,store/'.mochi'/n)
    dp,cp=port(),port(); owned=[];logs=[]
    env=os.environ.copy();env.update(LEAN_NUM_THREADS='6',MOCHI_AUTO_UPGRADE='0',MOCHI_CAS='0',MOCHI_DISK_FLOOR_MB='1024')
    for k in ['MOCHI_REMOTE','MOCHI_FOOTPRINT','MOCHI_LEAN_FACTS']:env.pop(k,None)
    # Dummy private token; public read request never sends a production credential.
    token=a.out/'token';token.write_text('private-compression-fixture\n')
    def spawn(cmd,cwd=None):
        log=(a.out/('process-'+str(len(owned))+'.log')).open('wb');logs.append(log)
        p=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True);owned.append(p);return p
    def ready(p,pr):
        for _ in range(600):
            if p.poll() is not None:raise RuntimeError('owned server exited')
            try:
                with socket.create_connection(('127.0.0.1',pr),.1):return
            except OSError:time.sleep(.1)
        raise TimeoutError('owned server readiness')
    try:
        daemon=spawn([str(a.daemon),'serve','--port',str(dp),'--token-file',str(token),'--hot','--no-mapped','--plan-pool','1','--land-mem-mb','3222'],store);ready(daemon,dp)
        projects=a.out/'projects.caddy';projects.write_text('handle /cove/api/* {\nuri strip_prefix /cove\nreverse_proxy 127.0.0.1:'+str(dp)+'\n}\n')
        config=a.config.read_text().replace('mochi.kirancodes.me {','http://127.0.0.1:'+str(cp)+' {').replace('import /etc/caddy/mochi-projects.caddy','import '+str(projects)).replace('import /etc/caddy/mochi-auth.caddy','').replace('127.0.0.1:7878','127.0.0.1:'+str(dp))
        cfg=a.out/'Caddyfile';cfg.write_text('{\nadmin off\nauto_https off\n}\n'+config)
        caddy=spawn([str(a.caddy),'run','--config',str(cfg),'--adapter','caddyfile']);ready(caddy,cp)
        wrappers=a.out/'bin';wrappers.mkdir();real=shutil.which('curl')
        args=['--write-out','%output{'+str(a.out/'curl.json')+'}%{json}','--dump-header',str(a.out/'headers')]
        if a.rate:args+=['--limit-rate',a.rate]
        wrapper=wrappers/'curl';wrapper.write_text('#!/usr/bin/python3\nimport subprocess,sys,pathlib\npathlib.Path('+repr(str(a.out/'accept-encoding-requested'))+').write_text(str(\"--compressed\" in sys.argv))\nsys.exit(subprocess.call('+repr([real])+ '+sys.argv[1:]+'+repr(args)+'))\n');wrapper.chmod(0o755)
        env['PATH']=str(wrappers)+':'+env['PATH']; start=time.monotonic()
        with (a.out/'clone.log').open('wb') as f:
            rc=subprocess.call(['/usr/bin/time','-v','-o',str(a.out/'time.txt'),str(a.client),'clone','http://127.0.0.1:'+str(cp)+'/cove',str(a.out/'clone')],env=env,stdout=f,stderr=subprocess.STDOUT)
        seconds=time.monotonic()-start;assert rc==0,(a.out/'clone.log').read_text()
        hashes={n:sha(a.out/'clone/.mochi'/n) for n in ['objects','log']}
        assert hashes=={n:sha(a.fixture/'.mochi'/n) for n in hashes}
        timing=(a.out/'time.txt').read_text();wire=json.loads((a.out/'curl.json').read_text())
        headers=(a.out/'headers').read_text()
        result=dict(seconds=seconds,rate=a.rate,client_peak_kib=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',timing)[1]),
            curl={k:wire.get(k) for k in ['size_download','size_upload','time_connect','time_appconnect','time_starttransfer','time_total','num_connects','http_version','speed_download']},
            gzip='content-encoding: gzip' in headers.lower(),canonical_sha256=hashes,client_sha256=sha(a.client),daemon_sha256=sha(a.daemon),passed=True)
        (a.out/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
    finally:
        for p in reversed(owned):
            if p.poll() is None:os.killpg(p.pid,signal.SIGTERM)
        for p in reversed(owned):
            try:p.wait(timeout=10)
            except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
        for f in logs:f.close()
if __name__=='__main__':main()

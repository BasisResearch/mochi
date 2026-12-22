"""Private replay driver. All store writes target fresh copies on loopback."""
import concurrent.futures as cf
import contextlib
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import socket
import shutil
import subprocess as sp
import sys
import threading
import time
from prepare import env,frame_ends

os.umask(0o077)

def memory(pid):
    """Sample daemon and direct children in bytes. Zero means unavailable."""
    if sys.platform == "darwin":
        lib = ctypes.CDLL("/usr/lib/libproc.dylib")
        ids = (ctypes.c_int * 64)()
        lib.proc_listchildpids(pid, ids, ctypes.sizeof(ids))

        def rss(n):
            info = (ctypes.c_uint64 * 32)()
            return info[1] if lib.proc_pidinfo(n, 4, 0, info, ctypes.sizeof(info)) >= 16 else 0
    elif sys.platform.startswith("linux"):
        ids = set()
        for f in Path(f"/proc/{pid}/task").glob("*/children"):
            with contextlib.suppress(OSError):
                ids.update(map(int, f.read_text().split()))

        def rss(n):
            try:
                return int(Path(f"/proc/{n}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
            except (OSError, IndexError):
                return 0
    else:
        return 0, 0
    return rss(pid), sum(rss(n) for n in ids if n > 0)

def digest(root):
    h=hashlib.sha256()
    for f in sorted(root.rglob('*')):
        if '.mochi' in f.parts: continue
        if f.is_symlink():
            h.update(b'link\0'+str(f.relative_to(root)).encode()+b'\0'+os.readlink(f).encode()+b'\0')
            continue
        if not f.is_file(): continue
        h.update(str(f.relative_to(root)).encode()+b'\0')
        h.update(bytes([bool(f.stat().st_mode&0o111)]))
        h.update(hashlib.sha256(f.read_bytes()).digest())
    return h.hexdigest()

def metadata(root):
    # The local creation time, remote identity and cached basis vary by run.
    return {str(f.relative_to(root)): hashlib.sha256(f.read_bytes()).hexdigest()
            for f in (root/".mochi").rglob("*")
            if f.is_file() and not f.is_symlink() and f.relative_to(root/".mochi").as_posix() not in
            {"remote","project","start","created","status-basis","status-tip"}}

def store_counts(store):
    return {k:sum(1 for _ in frame_ends(store/".mochi"/k)) for k in ("log","objects")}

def case(a,scenario):
    if not re.fullmatch(r'(436|437|438)-(359|435|land|new)',scenario):
        raise ValueError("Invalid case")
    n=int(scenario.split('-')[0])
    mode=scenario.split('-')[1]
    fixtures=a.fixtures
    folder=a.out/scenario
    folder.mkdir(parents=True,exist_ok=False)
    store=folder/"store"
    shutil.copytree(fixtures/str(n),store)
    client=folder/"client"
    client.mkdir()
    ws=client/"ws"
    ws.mkdir()
    w={'359':'rv359','435':'rv435','land':'board','new':'new' }[mode]
    if mode!='new': shutil.copytree(fixtures/w,ws/w,symlinks=True)
    if a.race:
        assert mode!='new'
    e=env(folder)
    e.update(MOCHID_FOOTPRINT="0" if a.loaded else "1")
    if a.phase: e["MOCHID_"+a.phase]="1"
    with socket.socket() as sock:
        sock.bind(("127.0.0.1",0))
        port=sock.getsockname()[1]
    url=f"http://127.0.0.1:{port}"
    log=folder/"server.log"
    t=time.monotonic
    start=t()
    cmd=[a.daemon,"serve","--hot","--no-mapped" if a.loaded else "--footprint",
         "--plan-pool","2","--land-hard-ms",str(a.cap*1000),"--land-mem-mb",str(a.mb),
         "--status-basis-mb","1024","--port",str(port)]
    overlap=False
    active=threading.Event()
    stop=threading.Event()
    replies={}
    before_retry=None
    samples=[]
    def call(key,args):
        ts=t()
        p=sp.Popen([a.client,*args,"--remote",url,"--json"],cwd=client,env=e,
                   stdout=sp.PIPE,stderr=sp.PIPE,start_new_session=True)
        try: out,err=p.communicate(timeout=a.cap+100)
        except sp.TimeoutExpired:
            os.killpg(p.pid,signal.SIGKILL)
            out,err=p.communicate()
        elapsed=round((t()-ts)*1000)
        (folder/(key+'.stdout')).write_bytes(out)
        (folder/(key+'.stderr')).write_bytes(err)
        try: obj=json.loads(out)
        except ValueError: obj={}
        if not isinstance(obj,dict): obj={}
        replies[key]=dict(start_ms=round((ts-start)*1000)-boot,ms=elapsed,parsed=bool(obj),exit=obj.get("exit"),committed=obj.get("committed"),
            conflicts=len(obj['conflicts']) if isinstance(obj.get('conflicts'),list) else None,rc=p.returncode,ok=obj.get("ok"),base=obj.get("base"),
            change=obj.get("change"),flags=len(obj['flags']) if isinstance(obj.get('flags'),list) else None,response=hashlib.sha256(out).hexdigest())
    def watch(p):
        top=0
        since=None
        while not stop.wait(.1):
            r,c=memory(p.pid)
            samples.append((round((t()-start)*1000),r>>20,c>>20))
            if active.is_set() and c>0 and since is None: since=t()
            if t()-start > 300+a.cap or r+c > a.maxrss*1048576:
                (folder/'guard').write_text(str(samples[-1]))
                with contextlib.suppress(ProcessLookupError): os.killpg(p.pid,signal.SIGKILL)
                return
            if a.sample and p.poll() is None and c and since and t()-since>3 and not top and sys.platform=="darwin":
                ids=(ctypes.c_int*64)()
                ctypes.CDLL("/usr/lib/libproc.dylib").proc_listchildpids(p.pid,ids,ctypes.sizeof(ids))
                for i in ids:
                    if i>0:
                        top=i
                        sp.Popen(["/usr/bin/sample",str(i),"2","5","-file",str(folder/"sample.txt")],
                                 stdout=sp.DEVNULL,stderr=sp.DEVNULL)
                        break
    with log.open("wb") as f:
        p=sp.Popen(cmd,cwd=store,env=e,stdout=f,stderr=sp.STDOUT,start_new_session=True)
        th=threading.Thread(target=watch,args=(p,),daemon=True)
        th.start()
        try:
            while "ready on " not in log.read_text(errors="replace"):
                if p.poll()!=None or t()-start>170: raise RuntimeError("boot failed")
                time.sleep(.1)
            boot=round((t()-start)*1000)
            print(scenario,"boot",boot,flush=True)
            time.sleep(a.warm)
            samples.clear()
            if not a.race: active.set()
            main=["land",w] if mode=="land" else ["workspace","new",w,"--base","head"] if mode=="new" else ["refresh",w]
            with cf.ThreadPoolExecutor(2) as pool:
                job=pool.submit(call,"main",main)
                if a.race:
                    marker = "kind=agent:land rows=" if mode=="land" else "refresh planner="
                    due = t() + 60
                    while not job.done() and t() < due and marker not in log.read_text(errors="replace"):
                        if a.loaded and t()-start-boot/1000 > a.warm+5: break
                        time.sleep(.04)
                    active.set()
                    time.sleep(a.lag)
                    if not job.done() and (a.loaded or marker in log.read_text(errors="replace")):
                        call("peer",["workspace","new","peer","--base","head"])
                        m=replies["main"] if job.done() else None
                        overlap=m is None or replies["peer"]["start_ms"] < m["start_ms"]+m["ms"]
                job.result()
            if a.repeat:
                if mode!="land" or a.race: raise ValueError("repeat requires standalone land")
                if replies["main"]["rc"]!=1:
                    before_retry=store_counts(store)
                    shutil.copytree(fixtures/w,client/"saved",symlinks=True)
                    (ws/w).rename(client/"first")
                    (client/"saved").rename(ws/w)
                    call("retry",main)
            time.sleep(.3)
        finally:
            stop.set()
            th.join(2)
            if p.poll()==None:
                os.killpg(p.pid,signal.SIGTERM)
                try: p.wait(5)
                except sp.TimeoutExpired: os.killpg(p.pid,signal.SIGKILL)
                p.wait()
            (folder/"memory.json").write_text(json.dumps(samples))
    stages=[]
    for line in log.read_text(errors="replace").splitlines():
        if 'request id=' in line and 'kind=agent:' in line:
            stages.append(dict(re.findall(r'\b(kind|ms|concurrent|queue_ms|plan_ms|durable|dispatch_ms|publish_ms|wait_ms|replan_ms|outcome|rows_ms)=([^ ]+)',line)))
    if a.race:
        # Isolated fixture, exactly two clients. Require overlap at both
        # admitted agent requests, not merely concurrent client processes.
        want={"agent:workspace-new","agent:land" if mode=="land" else "agent:refresh"}
        actual={s["kind"] for s in stages if int(s.get("concurrent","0"))>1}
        overlap=overlap and want<=actual
    meta=store/".mochi"
    result=dict(case=scenario,boot=boot,overlap=overlap,cap=a.cap,child_mb=a.mb,loaded=a.loaded,guard=(folder/"guard").exists(),calls=replies,
                stages=stages,before_retry=before_retry,race=a.race,peak_parent=max((r for _,r,c in samples),default=0),
                peak_children=max((c for _,r,c in samples),default=0),
                peak_sum=max((r+c for _,r,c in samples),default=0),
                frames=len(list(frame_ends(meta/"log"))),objects=len(list(frame_ends(meta/"objects"))),
                files={x.name:digest(x) for x in ws.iterdir()},
                metadata={x.name:metadata(x) for x in ws.iterdir()},
                preserved=(digest(fixtures/w)==digest(ws/w)) if mode!='new' else None,
                bases={x.name:(x/".mochi/base").read_text().strip() for x in ws.iterdir() if (x/".mochi/base").exists()})
    (folder/"result.json").write_text(json.dumps(result))
    print(scenario,'done',[(k,v['rc'],v['ms']) for k,v in replies.items()],flush=True)
    if a.race and not overlap: raise RuntimeError("race missed server overlap")
    if not a.keep:
        shutil.rmtree(store)
        shutil.rmtree(client)

def main():
    import argparse
    p=argparse.ArgumentParser()
    for name in ['fixtures','client','daemon','out']:
        p.add_argument(name,type=lambda x:Path(x).resolve())
    p.add_argument('cases',nargs='+')
    for name in ['loaded','race','keep','sample','repeat']: p.add_argument('--'+name,action="store_true")
    p.add_argument('--cap',type=int,default=30)
    p.add_argument('--warm',type=float,default=1)
    p.add_argument('--lag',type=float,default=.4)
    p.add_argument('--phase')
    p.add_argument('--maxrss',type=int,default=9900)
    p.add_argument('--mb',type=int,default=7500)
    a=p.parse_args()
    if a.fixtures==a.out or a.fixtures in a.out.parents:
        raise ValueError("Use a separate, private output directory")
    a.out.mkdir(mode=0o700,parents=True,exist_ok=False)
    for name in a.cases: case(a,name)

if __name__=="__main__": main()

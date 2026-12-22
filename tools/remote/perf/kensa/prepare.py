"""Build private fixtures from a read-only store and a board overlay. Never contact the configured server."""
import os, json, subprocess as sp, time, sys, shutil, mmap
from pathlib import Path
import tempfile
os.umask(0o077)
def env(home):
    e=dict(PATH=os.environ["PATH"], LC_ALL="C", NO_PROXY="*", no_proxy="*",
           CURL_HOME=str(home), XDG_CONFIG_HOME=str(home))
    e.update(HOME=str(home), MOCHI_AUTO_UPGRADE="0", MOCHI_TELEMETRY="0", MOCHI_DISK_FLOOR="0", MOCHI_NO_MIRROR="1", MOCHI_TOKEN="private-fixture", LEAN_NUM_THREADS="3")
    return e

def frame_ends(path):
    with path.open("rb") as fd, mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ) as data:
        p=0
        while p<len(data):
            size=0
            for shift in range(0,64,7):
                b=data[p]
                p+=1
                size|=(b&127)<<shift
                if b<128: break
            else: raise ValueError("bad length")
            p+=size+8
            if p>len(data): raise ValueError("short frame")
            yield p

def prefix(src,dst,n):
    dst.mkdir(parents=True)
    for name,count,expected in [("objects",n,438),("log",2*n,876)]:
        f=src/name
        ends=list(frame_ends(f))
        assert len(ends)==expected,(name,len(ends))
        with f.open("rb") as inp,(dst/name).open("xb") as out:
            left=ends[count-1]
            while left:
                block=inp.read(min(left,1048576))
                assert block
                out.write(block)
                left-=len(block)
    with (dst/"events.jsonl").open("xb") as out:
        for line in (src/"events.jsonl").read_bytes().splitlines(keepends=True):
            if json.loads(line).get("change",0)>n: break
            out.write(line)

def prepare(m,src,overlay,dest):
    for base in (src,overlay):
        if dest == base or base in dest.parents:
            raise ValueError("The output directory must be separate from both inputs")
    if dest.exists(): raise FileExistsError(dest)
    dest.mkdir(mode=0o700)
    for n in (436,437,438):
        prefix(src/".mochi",dest/str(n)/".mochi",n)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        tmp=Path(tmp)
        shutil.copytree(dest/"436"/".mochi",tmp/".mochi")
        for n in (435,359,429):
            w="board" if n==429 else "rv"+str(n)
            start=time.monotonic()
            p=sp.run([m,"workspace","new",w,"--base",str(n),"--no-mapped","--adopt","--json"],cwd=tmp,env=env(dest),capture_output=True,timeout=240)
            print("checkout",n,round(time.monotonic()-start,2),p.returncode,flush=True)
            (dest/f"checkout{n}.err").write_bytes(p.stderr+p.stdout)
            assert p.returncode==0
            ws=tmp/"ws"/w
            assert int((ws/".mochi/base").read_text())==n
            if n==429:
                # Overlay only the four changed files and metadata from the captured status.
                for rel in ["coord/progress-manual.json","coord/progress.jsonl","coord/tasks.json","facts.md",".mochi/reads",".mochi/modes"]:
                    for root in (ws,overlay):
                        p=root/rel
                        if not p.is_file() or p.resolve()!=p:
                            raise ValueError("expected a regular file inside its workspace")
                    shutil.copyfile(overlay/rel,ws/rel)
            for name in ("remote","project"):
                (ws/".mochi"/name).unlink(missing_ok=True)
            ws.rename(dest/w)

if __name__=="__main__":
    if len(sys.argv)!=5:
        sys.exit("prepare.py CLIENT STORE BOARD_OVERLAY NEW_DIRECTORY")
    m,src,board,dest=map(lambda s:Path(s).resolve(),sys.argv[1:])
    prepare(m,src,board,dest)

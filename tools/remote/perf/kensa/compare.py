"""Compare private paired trials. Report numbers and equality only."""
import json
import sys
from pathlib import Path

def read(dirname):
    trials={}
    for f in sorted(Path(dirname).glob("*/result.json")):
        r=json.loads(f.read_text())
        if r["case"] in trials: raise ValueError("duplicate trial")
        trials[r["case"]]=r
    return trials

def check(t):
    """Check semantic outcomes before comparing times. Do not accept two failures."""
    failures=[]
    n,mode=t['case'].split('-')
    n=int(n)
    race=t.get("race")
    if race is None or (race and not t.get("overlap")): failures.append("no overlap evidence")
    if t["guard"] or not t["peak_sum"]: failures.append("guard or unknown RSS")
    if any(s.get("outcome","").startswith("refused") for s in t["stages"]):
        failures.append("refused")
    kinds={"land":"land", "new":"workspace-new"}
    for key,x in t["calls"].items():
        action="new" if key=="peer" else mode
        kind="agent:"+kinds.get(action,"refresh")
        stages=[s for s in t["stages"] if s.get("kind")==kind and
                s.get("outcome")=="answered" and {"queue_ms","plan_ms"}<=s.keys()]
        if len(stages)!= (2 if action=="land" and "retry" in t["calls"] else 1):
            failures.append("missing or duplicate "+kind)
        if not x["parsed"] or x["rc"]!=x["exit"]: failures.append("reply")
        if action=="land":
            if (x["rc"]!=3 or x["ok"] is not True or x["change"]!=n+1 or
                not x["conflicts"] or not t.get("preserved") or t["bases"].get("board")!=str(n+1)):
                failures.append("board outcome")
        elif action=="new":
            if x["rc"]!=0 or x["ok"] is not True or str(x["base"])!=t["bases"].get(key if key=="peer" else "new"):
                failures.append("checkout")
        elif x["rc"]==0:
            if x["ok"] is not True or x["base"]!=t["objects"] or t["bases"].get("rv"+mode)!=str(x["base"]):
                failures.append("base did not advance")
        elif x["rc"]!=4 or x["ok"] is not False or not x["conflicts"] or t["bases"].get("rv"+mode)!=mode or not t.get("preserved"):
            failures.append("open conflict outcome")
    if set(t["calls"])!={"main"} | ({"peer"} if race else set()) | ({"retry"} if t["before_retry"] else set()):
        failures.append("missing calls")
    if t["frames"]!=2*t["objects"]: failures.append("unexpected log count")
    if t["before_retry"] and t["before_retry"]!={"log":t["frames"],"objects":t["objects"]}:
        failures.append("duplicate retry publication")
    if t["before_retry"]:
        main=t["calls"]["main"]
        retry=t["calls"].get("retry",{})
        if not main.get("response") or main["response"]!=retry.get("response"):
            failures.append("changed receipt")
    # Checkout/refresh of a fork may publish a single synthetic merge.
    if race:
        head=t["calls"].get("peer",{}).get("base")
        if mode=="land":
            # A base-429 land forks from the frontier. A following checkout
            # must merge that new head too. Require a distinct publication
            # for each operation and the checked-out base from the second.
            writes=[(s["kind"],s.get("durable")) for s in t["stages"]
                    if s["kind"] in ("agent:land","agent:workspace-new") and "plan_ms" in s]
            if (t["objects"]!=n+2 or head!=n+2 or
                (any(d is not None for _,d in writes) and sorted(writes)!=
                 [("agent:land","1"),("agent:workspace-new","1")])):
                failures.append("board race ordering")
        elif head!=n+int(n>436) or t["objects"]!=head:
            failures.append("peer merge count")
    elif t["objects"]!=n+int(mode=="land" or (n>436 and t["calls"]["main"]["rc"]==0)):
        failures.append("unexpected change count")
    if not t["metadata"] or not t["files"]: failures.append("missing client")
    return failures

def run(loaded, mapped):
    if not loaded or loaded.keys()!=mapped.keys():
        raise ValueError("empty or unmatched case sets")
    bad=[]
    for k,r in loaded.items():
        s=mapped[k]
        if not r["loaded"] or s["loaded"]: raise ValueError("expected loaded then mapped")
        mismatches=[p for p in ("objects","frames","files","bases","metadata","cap","child_mb","race") if r[p]!=s[p]]
        if s["calls"].keys()!=r["calls"].keys(): mismatches.append("calls")
        for who in r["calls"].keys() & s["calls"].keys():
            a,b=r["calls"][who],s["calls"][who]
            if any(a.get(p)!=b.get(p) for p in ("rc","base","change","ok","flags","response")):
                mismatches.append(who)
        mismatches.extend(check(r)+check(s))
        print(k, "loaded/mapped ms", r["calls"]["main"]["ms"], s["calls"]["main"]["ms"],
              "peak MiB",r["peak_sum"],s["peak_sum"],"mismatches",sorted(set(mismatches)))
        if mismatches: bad.append(k)
    if bad: sys.exit("Check private evidence for "+", ".join(bad))

if __name__=="__main__":
    if len(sys.argv)!=3: sys.exit("compare.py LOADED MAPPED")
    run(read(sys.argv[1]),read(sys.argv[2]))

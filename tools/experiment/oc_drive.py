#!/usr/bin/env python3
"""Run one prepared opencode run from start to grade, on the box (as root): LEAD.md steps 3 to 8 for arms A and C.

  systemd-run --unit=e1-drive --collect -p KillMode=process python3 -B oc_drive.py RUN_DIR
  tmux -L e1 attach -r -t ROLE        watch one agent (ROLE: resolver, a1, ...); read-only

The agents live in tmux on the box, so no connection or laptop has to stay up (on 2026-12-19 a laptop
went to sleep and ended a pilot run's agents). It types only LEAD.md's two messages. What it did is in
/root/e1-1869/limits/RUN.drive.log, which the agents cannot read, and then in the run's folder."""
import json, pathlib, shutil, subprocess, sys, time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import oc_limit, oc_status

HERE = pathlib.Path(__file__).resolve().parent
NUDGE, TICKET = "Your change is not on main yet: run ../bin/land.", "New ticket in ../queue/."
AS = ["setpriv", "--reuid", "e1oc", "--regid", "e1oc", "--init-groups", "--no-new-privs"]
tmux = lambda *a: subprocess.run(["tmux", "-L", "e1", *a], capture_output=True, text=True)


def events(p):
    out = []
    for line in open(p) if p.exists() else []:
        try: out.append(json.loads(line))
        except ValueError: pass                       # a line still being written
    return out


class Run:
    def __init__(self, rd):
        self.rd, self.meta = rd, json.load(open(rd / "run.json"))
        self.arm = self.meta["arm"]
        self.log_f = open(oc_limit.OUT / f"{rd.name}.drive.log", "a")
        self.devs = [r for r in self.meta["workspaces"] if r not in ("resolver", "taskA")]

    def note(self, *a):
        print(time.strftime("%F %T"), *a, file=self.log_f, flush=True)

    def event(self, name, **kw):
        subprocess.run([*AS, str(self.rd / "bin" / "event"), name, *(f"{k}={v}" for k, v in kw.items())], cwd="/")
        self.note("event", name, kw)

    def say(self, role, text):
        tmux("send-keys", "-t", f"={role}:", "-l", text); time.sleep(1)
        tmux("send-keys", "-t", f"={role}:", "Enter"); self.note("told", role, repr(text))

    def stop(self, role, why):
        pid = oc_limit.process(self.rd, role)
        if pid: oc_limit.stop(pid)
        self.note("stopped", role, why)

    def tickets(self):
        return {p.name for p in (self.rd / "queue").glob("*.json")}

    def landed(self, role):
        """The grader's rule (grade_run.landings): a land without conflicts, or a resolve of its landing."""
        if self.arm == "A":
            return any(e["event"] == "land" and e.get("ws") == role and not e.get("conflicts") for e in events(self.rd / "events.jsonl"))
        evs = events(self.rd / "mochi/.mochi/events.jsonl")
        mine = [e for e in evs if e["event"] == "land" and e.get("workspace") == role]
        done = {i for e in evs if e["event"] == "resolve" for i in e.get("resolved", [])}
        return any(not e.get("conflicts") or f"L{e['change']}" in done for e in mine)

    def handed(self, role):
        return {e["ticket"] for e in events(self.rd / "events.jsonl") if e["event"] == "handoff" and e.get("item_ws") == role}

    def start(self):
        if tmux("ls").stdout.strip() or subprocess.run(["pgrep", "-u", "e1oc"], capture_output=True).returncode == 0:
            sys.exit("oc_drive: another run's agents are still there")
        if self.arm == "C":
            subprocess.Popen(["./bin/capture"], cwd=self.rd, stdin=subprocess.DEVNULL, start_new_session=True,
                             stdout=open(self.rd / "capture.err", "w"), stderr=subprocess.STDOUT)
            time.sleep(3)
        for role in ["resolver", *self.devs]:
            r = tmux("new-session", "-d", "-s", role, "-x", "180", "-y", "50", str(self.rd / "bin" / "agent"), role)
            for _ in range(40):
                if any(e["event"] == "spawned" and e.get("agent") == role for e in events(self.rd / "events.jsonl")): break
                time.sleep(.5)
            else:
                raise RuntimeError(f"{role} did not start: {r.stderr}")
            self.note("spawned", role)
        subprocess.run(["systemd-run", "-q", "--unit=e1-limit", "--collect", "-p", "Restart=on-failure", "-p", "RestartSec=2",
                        "-p", "StartLimitIntervalSec=0", "python3", "-B", str(HERE / "oc_limit.py"), str(self.rd)], check=True)

    def step(self, st):
        """One look at every agent. st: what was already done. Returns whether the run is over."""
        for name in sorted(self.tickets() - st["told"]):
            self.say("resolver", TICKET); st["told"].add(name)
        for role in self.devs:
            if role in st["closed"]: continue
            s = oc_status.look(self.rd, role)
            if s["state"] == "gone":
                self.note("gone", role, s.get("error", "")); st["closed"].add(role)
            elif s["state"] == "ended" and st["seen"].get(role) == s["messages"]:      # ended, and still so at the next look
                if s["error"]:
                    if role not in st["error"]: self.note("ERROR", role, s["error"]); st["error"].add(role)
                elif self.landed(role) or self.handed(role) and not self.handed(role) & self.tickets():
                    self.event("done", agent=role); self.stop(role, "done"); st["closed"].add(role)
                elif self.handed(role): pass                                           # its ticket is with the resolver
                elif role not in st["nudged"]:
                    self.say(role, NUDGE); self.event("nudge", agent=role); st["nudged"][role] = s["messages"]
                elif s["messages"] > st["nudged"][role]:
                    self.stop(role, "ended twice without landing"); st["closed"].add(role)
            st["seen"][role] = s.get("messages") if s["state"] == "ended" else None
        r = oc_status.look(self.rd, "resolver")
        idle = r["state"] == "gone" or not self.tickets() and r["state"] == "ended" and st["seen"].get("resolver") == r["messages"]
        st["seen"]["resolver"] = r.get("messages") if r["state"] == "ended" else None
        return idle and st["closed"] >= set(self.devs)

    def finish(self):
        self.stop("resolver", "run over")
        for _ in range(30):                                    # the limit script records each end, then stops by itself
            if subprocess.run(["systemctl", "is-active", "-q", "e1-limit"]).returncode: break
            time.sleep(1)
        tmux("kill-server")
        r = subprocess.run(["bash", str(HERE / "finish_oc.sh"), str(self.rd)], capture_output=True, text=True)
        self.note("finish rc", r.returncode, (r.stdout + r.stderr).strip()[-600:])
        if r.returncode == 0:
            for n in (".json", ".drive.log"):
                shutil.copy(oc_limit.OUT / (self.rd.name + n), self.rd / ("limits.json" if n == ".json" else "drive.log"))
        return r.returncode


def main():
    rd = pathlib.Path(sys.argv[1]).resolve(); oc_limit.OUT.mkdir(exist_ok=True)
    run = Run(rd)
    if run.arm not in "AC" or "taskA" in run.meta["workspaces"] or run.meta["status"] != "prepared":
        sys.exit("oc_drive: only for a prepared run of arm A or C without a scripted task A")
    run.start()
    st = {"told": set(), "closed": set(), "nudged": {}, "seen": {}, "error": set()}
    while True:
        try:
            if run.step(st): break
        except Exception as e:                                 # e.g. a busy database: look again
            run.note("look failed:", repr(e))
        time.sleep(5)
    sys.exit(run.finish())


if __name__ == "__main__":
    main()

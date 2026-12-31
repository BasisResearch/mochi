#!/usr/bin/env python3
"""`workspace new --reuse` on a private store: the same tree as a plain checkout, at every
generation, and a reply that carries only the files that differ."""
import argparse, os, re, secrets, shutil, signal, socket, subprocess, sys, tempfile, threading, time, urllib.error, urllib.request
from pathlib import Path

BIN = Path(__file__).resolve().parents[2] / "spec/.lake/build/bin"


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Counter:
    """A loopback proxy that records each request line and the size of its reply."""
    def __init__(self, target):
        self.target, self.seen = target, []
        self.l = socket.create_server(("127.0.0.1", 0))
        self.port = self.l.getsockname()[1]
        threading.Thread(target=self.accept, daemon=True).start()

    def accept(self):
        while True:
            a, _ = self.l.accept()
            threading.Thread(target=self.one, args=(a,), daemon=True).start()

    def one(self, a):
        b = socket.create_connection(("127.0.0.1", self.target))
        row = ["", 0]
        self.seen.append(row)

        def up():
            try:
                while x := a.recv(65536):
                    row[0] = row[0] or x.split(b"\r")[0].decode("latin1")
                    b.sendall(x)
                b.shutdown(socket.SHUT_WR)
            except OSError:
                pass
        threading.Thread(target=up, daemon=True).start()
        try:
            while x := b.recv(65536):
                row[1] += len(x)
                a.sendall(x)
        except OSError:
            pass
        a.close(); b.close()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--mochi", default=str(BIN / "mochi"))
    p.add_argument("--mochid", default=str(BIN / "mochid"))
    p.add_argument("--earlier-mochi", help="a client from before the base was kept whole")
    p.add_argument("--daemon-arg", action="append", default=[])
    o = p.parse_args()
    o.mochi, o.mochid = os.path.abspath(o.mochi), os.path.abspath(o.mochid)
    bad = []

    def check(name, ok, note=""):
        print(("ok    " if ok else "FAIL  ") + name + (f"  {note}" if note else ""), flush=True)
        if not ok:
            bad.append(name)

    with tempfile.TemporaryDirectory(prefix="mochi-reuse-") as t:
        d = Path(t); store = d / "s"; c = d / "c"; src = d / "src"
        for x in (store, c, src / "d", d / "home"):
            x.mkdir(parents=True)
        for i in range(40):
            (src / f"d/f{i}.txt").write_text(f"file {i}\n" * 400)
        (src / "d/raw.bin").write_bytes(bytes(range(256)) * 40)
        (src / "d/empty").write_bytes(b"")
        (src / "swap").mkdir()
        (src / "swap/file").write_text("was a file\n")
        (src / "swap/dir").mkdir()
        (src / "swap/dir/x").write_text("was in a directory\n")
        (src / "d/run.sh").write_text("#!/bin/sh\n"); (src / "d/run.sh").chmod(0o755)
        token = secrets.token_hex(16)
        (d / "tok").write_text(token)
        env = {k: v for k, v in os.environ.items() if not k.startswith("MOCHI_")}
        env.update(HOME=str(d / "home"), MOCHI_TOKEN=token, MOCHI_AUTO_UPGRADE="0")

        def cli(*a, cwd=c):
            return subprocess.run([o.mochi, *a], cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
        assert cli("init", cwd=store).returncode == 0
        assert cli("snapshot", "../src", cwd=store).returncode == 0
        port = free_port(); log = d / "log"
        with log.open("w") as f:
            daemon = subprocess.Popen([o.mochid, "serve", "--port", str(port), "--token-file", str(d / "tok"),
                                       "--private", "--hot", *(o.daemon_arg or ["--footprint"])],
                                      cwd=store, env=env, stdout=f, stderr=f)
        try:
            end = time.time() + 30
            while "ready on" not in log.read_text():
                if daemon.poll() is not None or time.time() > end:
                    sys.exit("daemon did not start:\n" + log.read_text()[-2000:])
                time.sleep(.05)
            # the manifest is published a moment after boot, and again after a landing
            def published(n):
                ask = urllib.request.Request(f"http://127.0.0.1:{port}/api/cli/rows/{n}", headers={"Authorization": "Bearer " + token})
                why = ""
                for _ in range(200):
                    try:
                        with urllib.request.urlopen(ask) as a:
                            a.read()
                            return n
                    except urllib.error.HTTPError as e:
                        why = e.read().decode()
                        if m := re.search(r"published rows are at change (\d+)", why):
                            if int(m[1]) > n:
                                return published(int(m[1]))
                    except OSError as e:
                        why = str(e)
                    time.sleep(.05)
                print(f"note: no manifest for change {n}: {why.strip()}")
                return n
            first = published(1)
            wire = Counter(port); url = ["--remote", f"http://127.0.0.1:{wire.port}"]

            def new(name, base, *x):
                wire.seen.clear()
                r = cli("workspace", "new", name, "--base", base, *x, *url)
                check(f"checkout {name} --base {base} {' '.join(x)}", r.returncode == 0, r.stderr.strip()[-160:] if r.returncode else "")
                sent = sum(n for q, n in wire.seen if q.startswith("POST"))
                whole = sum(n for q, n in wire.seen if "/api/cli/basis/" in q)
                return sent, whole

            def tree(w):
                r = c / "ws" / w
                return {str(f.relative_to(r)): (f.read_bytes(), f.stat().st_mode & 0o111) for f in r.rglob("*")
                        if f.is_file() and ".mochi" not in f.relative_to(r).parts}

            def same(w, plain):
                check(f"{w} is the plain checkout", tree(w) == tree(plain), f"{len(tree(w))} files, want {len(tree(plain))}")
                r = cli("diff", w, *url)
                check(f"{w} has no edits", r.returncode == 0 and not r.stdout, r.stdout[:80].replace("\n", "|"))

            full, _ = new("a", str(first))
            sent, whole = new("num", str(first), "--reuse", "a")
            check("a numbered base that is the head sends no file again", sent < full // 10 and whole == 0, f"{sent} of {full} bytes, {whole} for the base")
            same("num", "a")
            new("m", "head")
            (c / "ws/m/d/f0.txt").write_text("moved\n"); (c / "ws/m/d/new.txt").write_text("new\n"); (c / "ws/m/d/f1.txt").unlink()
            w = c / "ws/m/swap"
            (w / "file").unlink(); (w / "file").mkdir(); (w / "file/y").write_text("now a directory\n")
            shutil.rmtree(w / "dir"); (w / "dir").write_text("now a file\n")
            r = cli("land", "--intent", "move", "m", *url)
            check("land", r.returncode == 0, r.stderr[-160:] if r.returncode else "")
            published(first + 1)
            shutil.move(c / "ws", c / "aside"); new("fresh", "head")  # no workspace to reuse
            shutil.move(c / "ws/fresh", c / "aside/fresh"); (c / "ws").rmdir(); shutil.move(c / "aside", c / "ws")
            prev = "a"
            for g in ("g1", "g2", "g3"):
                sent, whole = new(g, "head", "--reuse", prev)
                check(f"{g} sends only what differs", sent < full // 10 and whole == 0, f"{sent} bytes, {whole} for the base")
                same(g, "fresh")
                prev = g
            (c / "ws/g3/d/f5.txt").write_text("private edit\n")
            new("e", "head", "--reuse", "g3"); same("e", "fresh")
            sent, whole = new("auto", "head")
            check("a plain checkout reuses its newest neighbour", sent < full // 10 and whole == 0, f"{sent} bytes, {whole} for the base")
            same("auto", "fresh")
            # the only neighbour has landed since it was made
            shutil.move(c / "ws", c / "aside"); (c / "ws").mkdir(); shutil.move(c / "aside/m", c / "ws/m")
            sent, whole = new("moved", "head")
            check("a neighbour that has landed since is still reused", sent < full // 10 and whole == 0, f"{sent} bytes, {whole} for the base")
            for w in ("m", "moved"):
                shutil.move(c / "ws" / w, c / "aside" / w)
            (c / "ws").rmdir(); shutil.move(c / "aside", c / "ws"); same("moved", "fresh")
            # an older base: the server sends a whole tree and names no deletions
            new("back", str(first), "--reuse", "g1"); same("back", "a")
            # a base file for another change, then none
            old = c / "ws/g2/.mochi"
            shutil.copy(c / "ws/a/.mochi/status-basis", old / "status-basis")
            new("h", "head", "--reuse", "g2"); same("h", "fresh")
            (old / "status-basis").unlink()
            new("i", "head", "--reuse", "g2"); same("i", "fresh")
            if o.earlier_mochi:
                # its base file lacks the files its manifest names
                new("bump", "head"); (c / "ws/bump/d/f3.txt").write_text("bumped\n")
                r = cli("land", "--intent", "bump", "bump", *url)
                published(first + 2)
                now, o.mochi = o.mochi, o.earlier_mochi
                new("p", "head", "--reuse", "g1")
                o.mochi = now
                new("q", "head", "--reuse", "p"); new("late", "head", "--reuse", "absent"); same("q", "late")
                r = cli("diff", "p", *url)
                check("diff of the earlier checkout", r.returncode == 0 and not r.stdout, r.stdout[:80])
            # a base with a conflicted file: no clean base is served for it
            for x in ("c1", "c2"):
                new(x, "head"); (c / f"ws/{x}/d/f9.txt").write_text(f"{x}\n")
            for x in ("c1", "c2"):
                cli("land", "--intent", x, x, *url)
            new("con", "head", "--reuse", "g1")
            shutil.move(c / "ws", c / "aside"); new("plain", "head")
            shutil.move(c / "ws/plain", c / "aside/plain"); (c / "ws").rmdir(); shutil.move(c / "aside", c / "ws")
            check("a conflicted base checks out the same", tree("con") == tree("plain") and (c / "ws/con/.mochi/conflicts").is_dir())
            env["MOCHI_TOKEN"] = "wrong"
            r = cli("workspace", "new", "no", "--base", "head", "--reuse", "g1", *url)
            check("wrong token refused, nothing left behind", r.returncode != 0 and not (c / "ws/no").exists())
        finally:
            daemon.send_signal(signal.SIGTERM)
            try:
                daemon.wait(10)
            except subprocess.TimeoutExpired:
                daemon.kill()
    print("reuse_checkout_test:", "FAIL " + "; ".join(bad) if bad else "ok")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())

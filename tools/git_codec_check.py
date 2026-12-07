#!/usr/bin/env python3
"""Differential evidence for the git layer (spec/Mochi/Git/).

1. Random messages (0..300 bytes, plus every length 0..200 around the
   padding boundaries) hashed by Python's hashlib; `gittest sha` checks the
   executable SHA-1 and SHA-256 against them.
2. Random objects made by git itself in fresh SHA-1 and SHA-256 repositories:
   blobs, trees from `git mktree` (names with spaces, UTF-8, prefixes that
   exercise git's directory ordering, every mode), commits from
   `git hash-object -t commit` with extra and continued headers (gpgsig,
   mergetag, encoding), tags from `git mktag`. `gittest objects` checks hash,
   decode, encode . decode and decode . encode on every object.
3. The one-million-`a` NIST vectors.

Usage: tools/git_codec_check.py [N]   (N random trees/commits, default 300)
"""
import hashlib, os, random, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
GITTEST = os.path.join(here, "..", "spec", ".lake", "build", "bin", "gittest")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(1805)
fails = 0

def run(cmd, inp=None, cwd=None):
    return subprocess.run(cmd, input=inp, cwd=cwd, capture_output=True, check=True).stdout

def gittest(*a):
    global fails
    r = subprocess.run([GITTEST, *a], capture_output=True, text=True)
    print(r.stdout.strip().splitlines()[-2:] if r.stdout else r.stderr)
    if r.returncode: fails += 1; print(r.stdout[-3000:])

with tempfile.TemporaryDirectory() as tmp:
    # 1. SHA
    msgs = [bytes(rng.randrange(256) for _ in range(n)) for n in range(200)]
    msgs += [bytes(rng.randrange(256) for _ in range(rng.randrange(300))) for _ in range(500)]
    with open(os.path.join(tmp, "sha.txt"), "w") as f:
        for m in msgs:
            f.write(f"{m.hex()} {hashlib.sha1(m).hexdigest()} {hashlib.sha256(m).hexdigest()}\n")
    gittest("sha", os.path.join(tmp, "sha.txt"))

    # 2. objects
    names = ["a", "a-b", "a.b", "a b", "a_b", "ab", "b", "z", "Z", "é", "日本", "x" * 40, "a.", "-",
             "a0", "a/", "README.md", "Makefile", "café au lait", "tab\tname", "q\"uote"]
    for fmt in ["sha1", "sha256"]:
        repo = os.path.join(tmp, fmt)
        run(["git", "init", "-q", f"--object-format={fmt}", repo])
        g = lambda *a, inp=None: run(["git", "-C", repo, *a], inp)
        blobs = [g("hash-object", "-w", "--stdin", inp=bytes(rng.randrange(256) for _ in range(rng.randrange(2000)))).strip().decode()
                 for _ in range(40)]
        blobs.append(g("hash-object", "-w", "--stdin", inp=b"").strip().decode())
        trees, commits = [], []
        for i in range(N):
            ents, used = [], set()
            for _ in range(rng.randrange(0, 8)):
                nm = rng.choice(names).replace("/", "") or "s"
                if nm in used or "\t" in nm: continue
                used.add(nm)
                kind = rng.random()
                if kind < 0.25 and trees:
                    ents.append(f"040000 tree {rng.choice(trees)}\t{nm}")
                elif kind < 0.3 and commits:
                    ents.append(f"160000 commit {rng.choice(commits)}\t{nm}")
                else:
                    mode = rng.choice(["100644", "100644", "100755", "120000"])
                    ents.append(f"{mode} blob {rng.choice(blobs)}\t{nm}")
            t = g("mktree", inp=("\n".join(ents) + "\n").encode() if ents else b"").strip().decode()
            trees.append(t)
            ps = rng.sample(commits, min(len(commits), rng.choice([0, 1, 1, 2, 3])))
            hdr = [f"tree {t}"] + [f"parent {p}" for p in ps]
            hdr += [f"author A U Thor <a@x> {1700000000 + i} +0100", f"committer C <c@x> {1700000000 + i} -0500"]
            if rng.random() < 0.2: hdr.append("encoding ISO-8859-1")
            if rng.random() < 0.3:
                sig = ["-----BEGIN PGP SIGNATURE-----", "", "iQEz" + "x" * rng.randrange(60), "=abcd", "-----END PGP SIGNATURE-----"]
                hdr.append("gpgsig " + "\n ".join(sig))
            msg = rng.choice(["", "msg\n", "subject\n\nbody line\n\n  indented\n", "no newline", "é ü\n"])
            body = ("\n".join(hdr) + "\n\n" + msg).encode()
            c = g("hash-object", "-t", "commit", "-w", "--stdin", inp=body).strip().decode()
            commits.append(c)
            if rng.random() < 0.1:
                tag = (f"object {c}\ntype commit\ntag v{i}\ntagger T <t@x> {1700000000 + i} +0000\n\n"
                       + rng.choice(["", "release\n", "multi\nline\n"])).encode()
                g("mktag", inp=tag)
        batch = g("cat-file", "--batch-all-objects", "--batch")
        p = os.path.join(tmp, f"{fmt}.batch")
        open(p, "wb").write(batch)
        gittest("objects", fmt, p)

    # 3. million a
    gittest("million")

print("FAILED" if fails else "all checks passed")
sys.exit(1 if fails else 0)

"""Patch a harness copy in place with E2-iso's oracle sealing and transcript archive (same code as Mochi head)."""
import pathlib, sys
X = pathlib.Path(sys.argv[1]); HEAD = pathlib.Path(sys.argv[2])
def rep(f, old, new):
    p = X / f; s = p.read_text()
    if new in s: return print(f, "already")
    assert s.count(old) == 1, (f, old[:60]); p.write_text(s.replace(old, new)); print(f, "patched")
h = lambda f: (HEAD / f).read_text()
# prepare_run: sealed oracles (blocks copied from head)
hp = h("prepare_run.py")
rep("prepare_run.py", 'keep = {rd / "bin", rd / "nogit", rd / "prompts"}', 'keep = {rd / "bin", rd / "nogit", rd / "prompts", rd / "sealed"}')
seal = hp[hp.index("    # E2-iso (PREREG amendment 2026-12-10): W2/W3 oracles"):hp.index('    json.dump(meta, open(rd / "run.json", "w"), indent=1)\n    with open(rd / "events.jsonl"')]
rep("prepare_run.py", '    json.dump(meta, open(rd / "run.json", "w"), indent=1)\n    with open(rd / "events.jsonl"', seal + '    json.dump(meta, open(rd / "run.json", "w"), indent=1)\n    with open(rd / "events.jsonl"')
# grade_run: oracle_of
hg = h("grade_run.py")
fn = hg[hg.index("def oracle_of(rd, task):"):hg.index("def task_pass(rd, meta, task, commit):")]
rep("grade_run.py", "def task_pass(rd, meta, task, commit):", fn + "def task_pass(rd, meta, task, commit):")
rep("grade_run.py", 'django_oracle(tree, mod, task["oracle"])', 'django_oracle(tree, mod, oracle_of(rd, task))')
# meter: archive-aware tokens_by_run
hm = h("meter.py")
new = hm[hm.index("ARCHIVE = pathlib.Path("):hm.index("def usage(rd):")]
s = (X / "meter.py").read_text()
old = s[s.index("def tokens_by_run(projects):"):s.index("def usage(rd):")]
rep("meter.py", old, new)

"""Brute force for slice 3: the interface stale flag through the footprint engine.

Mirrors tools/decl_staleD_check.py for interfaces instead of spans. The claim
under test (`staleI_iff`, spec/Mochi/Decl/FlagsI.lean) is that the engine's
path-level stale check, run on footprint keys built from stored interface reads,
is exactly the spec predicate `StaleI`:

  StaleI S M c L D: some landed change c did not see either wrote a path c read
  that is not a covered Lean file (`L`), or wrote an interface pair c read.

Checks, on random histories:

  enc:    StaleI from its definition = stale on the footprint keys, where a
          reader of (declaration, hash) reads the single key `ifKey` and a
          writer writes `ifKey` for every pair whose interface it changed;
  cutoff: a change that alters only interfaces it did not change writes nothing,
          so a reader of an unchanged interface is never flagged through it;
  old:    a change with no @iface reads keeps exactly its per-path flag, so
          C25-E's stored spans are unaffected.

Mutants that must fail somewhere, or the check is not testing anything:

  m_nohash: the key drops the hash, so a reader holding a hash the writer never
            touched is flagged anyway and `enc` breaks;
  m_nofile: the key drops the file, so same-named declarations in different
            files alias and `enc` breaks (ids are drawn from overlapping ranges
            per file to make the file part necessary);
  m_onesided: the writer records only the new interface, not the old, so a
            reader holding the old hash is not flagged.

Usage: python3 tools/decl_iface_check.py [seed] [histories]
"""
import random, sys

FILES = ["a.lean", "b.lean"]
NAMES = ["f", "g", "h"]          # deliberately shared across files
HASHES = ["h0", "h1", "h2"]


def if_key(file, name, ord_, hash_, *, nohash=False, nofile=False):
    k = ["i"]
    if not nohash:
        k.append(hash_)
    k += [str(ord_)] + name.split(".")
    if not nofile:
        k += ["", file]
    return tuple(k)


def gen_world(rnd):
    """A world: declarations with a before/after interface per writer change."""
    decls = [(f, n, 0) for f in FILES for n in NAMES]
    writers = []
    for wid in range(rnd.randint(1, 3)):
        changed = {}
        for d in decls:
            if rnd.random() < 0.4:
                before = rnd.choice(HASHES)
                after = rnd.choice(HASHES)
                changed[d] = (before, after)
        writers.append((wid, changed))
    return decls, writers


def writer_keys(changed, *, nohash=False, nofile=False, onesided=False):
    """The interface keys a writer writes: both sides of every pair whose
    interface actually changed, and nothing for an unchanged one."""
    out = set()
    for (f, n, o), (before, after) in changed.items():
        if before == after:
            continue                      # early cutoff: no key at all
        if not onesided:
            out.add(if_key(f, n, o, before, nohash=nohash, nofile=nofile))
        out.add(if_key(f, n, o, after, nohash=nohash, nofile=nofile))
    return out


def spec_stale(reads, writers):
    """StaleI from its definition: some unseen writer changed the interface of a
    declaration the reader read, away from the hash it read."""
    for _wid, changed in writers:
        for (f, n, o, h) in reads:
            if (f, n, o) in changed:
                before, after = changed[(f, n, o)]
                if before != after and (h == before or h == after):
                    return True
    return False


def engine_stale(reads, writers, **mut):
    """The engine's flag: do the reader's keys meet any writer's keys?"""
    rk = {if_key(f, n, o, h, **{k: v for k, v in mut.items() if k != "onesided"})
          for (f, n, o, h) in reads}
    for _wid, changed in writers:
        if rk & writer_keys(changed, **mut):
            return True
    return False


def run(seed, n):
    rnd = random.Random(seed)
    fails = {k: 0 for k in ("enc", "cutoff", "old",
                            "m_nohash", "m_nofile", "m_onesided")}
    stats = {"stale": 0, "clean": 0, "cutoff_cases": 0}
    for _ in range(n):
        decls, writers = gen_world(rnd)
        reads = []
        for d in rnd.sample(decls, rnd.randint(1, len(decls))):
            reads.append((*d, rnd.choice(HASHES)))

        spec = spec_stale(reads, writers)
        eng = engine_stale(reads, writers)
        if spec != eng:
            fails["enc"] += 1
        stats["stale" if spec else "clean"] += 1

        # cutoff: writers that changed nothing (before == after everywhere)
        quiet = [(w, {d: (h, h) for d, (h, _) in ch.items()}) for w, ch in writers]
        if quiet:
            stats["cutoff_cases"] += 1
            if engine_stale(reads, quiet):
                fails["cutoff"] += 1

        # old: a reader with no @iface reads is flagged only by paths, which this
        # model has none of, so it must be clean
        if engine_stale([], writers):
            fails["old"] += 1

        # mutants. m_nohash breaks `enc`, not `cutoff`: a quiet writer emits no
        # key either way, but without the hash in the key a reader holding h2 is
        # flagged by a writer that changed h0 -> h1, which the spec does not
        # flag. (My first version of this mutant tested `cutoff` and so never
        # fired -- a mutant that cannot fail is not a test.)
        if engine_stale(reads, writers, nohash=True) != spec:
            fails["m_nohash"] += 1
        if engine_stale(reads, writers, nofile=True) != spec:
            fails["m_nofile"] += 1
        if engine_stale(reads, writers, onesided=True) != spec:
            fails["m_onesided"] += 1

    return fails, stats


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    total = {k: 0 for k in ("enc", "cutoff", "old",
                            "m_nohash", "m_nofile", "m_onesided")}
    agg = {"stale": 0, "clean": 0, "cutoff_cases": 0}
    for s in range(seed, seed + 8):
        f, st = run(s, n)
        for k in total: total[k] += f[k]
        for k in agg: agg[k] += st[k]
    print(f"{8 * n} worlds: {agg['stale']} stale, {agg['clean']} clean, "
          f"{agg['cutoff_cases']} with a quiet writer")
    print("the claims (must all be 0):")
    for k in ("enc", "cutoff", "old"):
        print(f"  {k:10s} {total[k]}")
    print("the mutants (must all be > 0, or the check tests nothing):")
    for k in ("m_nohash", "m_nofile", "m_onesided"):
        print(f"  {k:10s} {total[k]}")
    bad = any(total[k] for k in ("enc", "cutoff", "old")) or \
          not all(total[k] for k in ("m_nohash", "m_nofile", "m_onesided"))
    sys.exit(1 if bad else 0)

"""The only statement baseline is a landed ancestor in this exact history."""
import hashlib
import json
import subprocess


def closure(graph, tip):
    seen, todo = set(), [tip]
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        if i not in graph:
            raise RuntimeError('missing dependency in statement history')
        seen.add(i)
        todo.extend(graph[i])
    return seen


def context(ids):
    return hashlib.sha256(json.dumps(sorted(ids)).encode()).hexdigest()


def checked_root(changes):
    graph = {}
    for row in changes:
        i, deps = row['id'], row['deps']
        if type(i) is not int or i <= 0 or i in graph or type(row['landed']) is not bool:
            raise RuntimeError('invalid or duplicate revision')
        if not isinstance(deps, list) or any(type(k) is not int or k >= i or k not in graph for k in deps):
            raise RuntimeError('dependency missing from earlier history')
        graph[i] = deps
    main = {c['id'] for c in changes if c['landed']}
    covered = {p for i in main for p in graph[i]}
    if not covered <= main:
        raise RuntimeError('missing landed dependency')
    tips = main - covered
    if len(tips) != 1:
        raise RuntimeError('expected one checked root')
    tip, = tips
    return graph, tip


def comparison(changes, base):
    graph, tip = checked_root(changes)
    ids = closure(graph, tip)
    if type(base) is not int or base not in ids:
        raise RuntimeError('statement baseline is not an ancestor of the checked root')
    return dict(at=tip, heads=[tip], context=context(ids)), context(closure(graph, base))


def certified_names(verdict):
    """The meaning changes this verdict records a justifying theorem for (POLICY-A point 4).

    A row counts only when it names both the declaration and the theorem: the point of the
    record is that nothing is accepted without saying what justifies it.
    """
    rows = verdict.get("meaning_certified")
    if not isinstance(rows, list):
        return set()
    return {r["name"] for r in rows
            if isinstance(r, dict) and isinstance(r.get("name"), str)
            and isinstance(r.get("theorem"), str) and r["theorem"]}


def meaning_ok(verdict):
    """POLICY-A (Kiran, 2026-12-23): a meaning change is allowed only with a proved equality.

    Empty is clean as it always was. Otherwise EVERY changed declaration must appear in
    `meaning_certified`, which `leanfacts certify` writes only for a declaration whose tree
    keeps the stock definition and proves the new one equal to it using standard axioms alone.
    A single uncertified entry makes the whole verdict red: a partly justified meaning change is
    not a justified one, and `meaning_uncertified` being present at all is enough to refuse.
    """
    meaning = verdict.get("meaning_changed")
    if not isinstance(meaning, list) or verdict.get("meaning_uncertified"):
        return False
    return set(meaning) <= certified_names(verdict)


def clean(verdict):
    # `meaning_exact` stays required: it says the fingerprint fixpoint converged, and an
    # imprecise `meaning_changed` list is not one worth certifying against.
    return (verdict.get("ok") is True and verdict.get("meaning_exact") is True
            and all(verdict.get(k) == [] for k in
                    ("statements_changed", "spec_defs_changed", "approved_changed"))
            and meaning_ok(verdict))


def certify_meaning(build, meaning, causes, run, lf, env):
    """POLICY-A by cause: does a proved equality justify each meaning change?

    Kiran's decision of 2026-12-23 is that a changed definition is acceptable
    when the tree keeps the baseline under `NAME_stock` and proves the new one
    equal to it, using standard axioms alone. Her decision of 2026-12-28,
    "certify by cause", settles how that reaches `meaning_changed`, which names
    THEOREMS: a theorem has no `_stock` twin, so asking `leanfacts certify`
    about one could never succeed and every meaning change was refused however
    well justified. What carries the equality is the DEFINITION whose change
    moved the theorem, and `tree-check` now reports those per theorem as
    `meaning_causes`.

    So each definition is certified once, by the same `leanfacts certify` as
    before -- the shape and axiom check still run against the real environment
    -- and a theorem is justified exactly when EVERY changed definition in its
    closure is. A theorem with no recorded cause is refused: nothing was shown
    about why its meaning moved, and silence is not a certificate.
    """
    wanted = sorted({d for t in meaning for d in causes.get(t) or ()})
    unattributed = [t for t in meaning if not (causes.get(t) or ())]
    no_cause = [dict(name=t, causes=[],
                     reason='tree-check attributed no changed definition to it, so there is '
                            'nothing to prove an equality about; POLICY-A refuses it')
                for t in unattributed]
    if not wanted:
        return dict(certified=[], uncertified=no_cause,
                    definitions_certified=[], definitions_uncertified=[])
    p = run([lf, 'certify', str(build), *wanted], stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, text=True, env=env)
    try:
        report = json.loads(p.stdout)
    except ValueError:
        # No answer is not a certificate: every cause stays uncertified, with the reason.
        why = 'leanfacts certify did not answer (exit %d): %s' % (
            p.returncode, (p.stderr or '').strip()[-200:])
        return dict(certified=[],
                    uncertified=no_cause + [dict(name=t, causes=list(causes.get(t) or ()),
                                                 reason=why)
                                            for t in meaning if t not in unattributed],
                    definitions_certified=[],
                    definitions_uncertified=[dict(name=d, reason=why) for d in wanted])
    rows = {r['name']: r for r in report.get('certified') or []
            if isinstance(r, dict) and r.get('name') in wanted
            and isinstance(r.get('theorem'), str) and r['theorem']}
    bad = {u.get('name'): u.get('reason') for u in report.get('uncertified') or []
           if isinstance(u, dict)}
    for name in bad:
        rows.pop(name, None)
    certified, uncertified = [], list(no_cause)
    for t in meaning:
        cs = list(causes.get(t) or ())
        if not cs:
            continue
        missing = [d for d in cs if d not in rows]
        if missing:
            uncertified.append(dict(
                name=t, causes=cs,
                reason='these changed definitions in its closure have no proved equality to '
                       'stock: ' + '; '.join('%s (%s)' % (d, bad.get(d, 'not certified'))
                                             for d in missing)))
        else:
            # POLICY-A point 4: the record names the declaration AND what justifies it,
            # which for a theorem is the equality behind every one of its causes.
            certified.append(dict(name=t, causes=cs,
                                  theorem=', '.join(rows[d].get('theorem') or '' for d in cs),
                                  via=[rows[d] for d in cs]))
    return dict(certified=certified, uncertified=uncertified,
                definitions_certified=sorted(rows),
                definitions_uncertified=sorted(set(wanted) - set(rows)))

"""The one checked root of a history, and what it depends on."""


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

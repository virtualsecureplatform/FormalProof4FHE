"""Produce backward invariants. The Lean kernel checks each certificate."""
from collections import defaultdict, deque

from .project import require


NEVER, ANY = False, True


def back(op, choice, q):
    if q is NEVER or op[0] in {"skip", "visit"}:
        return q
    tag, *args = op
    if tag == "guard":
        if q is ANY:
            return tuple(args)
        return NEVER if args[0] == q[0] and args[1] != q[1] else q
    if q is ANY:
        return ANY
    d = args[-1] if tag in ("call", "predicate") else args[0]
    if q[0] != d:
        return q
    if tag == "copy":
        return args[1], q[1]
    if tag == "set":
        return args[1] == q[1]
    if tag == "predicate":
        return choice != q[1]
    require(tag in ("call", "unknown"), op)
    return choice == q[1]


def backward(edges):
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for i, op, j in edges:
        incoming[j].append((i, op))
        outgoing[i].append((op, j))
    need = defaultdict(lambda: NEVER)
    need[0] = ANY
    todo = deque([0])
    while todo:
        j = todo.popleft()
        for i, op in incoming[j]:
            for choice in (False, True):
                h = back(op, choice, need[j])
                if h is NEVER or need[i] is ANY or h == need[i]:
                    continue
                need[i] = h if need[i] is NEVER else ANY
                todo.append(i)
    return incoming, outgoing, need


def forced(edges, label):
    _, _, need = backward([e for e in edges if e[1][0] not in ("call", "visit", "predicate")
                            or e[1][1] != label])
    require(need[1] is NEVER, label, "possible bypass")
    return {i: (h, 0) for i, h in need.items()}


def certificate(edges, plan, names):
    incoming, outgoing, need = backward(edges)
    # A deliberately empty set of accepting paths would verify every
    # plan. Independently require that the entry has a live invariant.
    require(need[1] is ANY, "no live entry", need[1])
    labels = {v: k for k, v in names.items()}
    pos, todo = {1: 0}, deque([1])
    while todo:
        i = todo.popleft()
        for op, j in outgoing[i]:
            for choice in (False, True):
                h = back(op, choice, need[j])
                if h is NEVER:
                    continue
                n = pos[i]
                if op[0] in ("call", "predicate", "visit"):
                    require(op[0] == "visit" or choice, "unverified result", labels[op[1]],
                            i, j, need[j])
                    require(n < len(plan), "extra event", labels[op[1]], i, j)
                    loop, must = plan[n]
                    if op[1] in must:
                        n += 1
                    else:
                        require(op[1] in loop, "expected", [labels[t] for t in must],
                                "got", labels[op[1]], "at", i)
                require(pos.get(j, n) == n, "alternate exit", i, j, n, pos.get(j))
                if j not in pos:
                    pos[j] = n
                    todo.append(j)
    require(pos.get(0) == len(plan), "missing successful return", pos.get(0))
    # A path starting inside an error epilogue with a forged return tag
    # can still reach the exit. Prove these suffixes independently.
    todo = deque(pos)
    while todo:
        j = todo.popleft()
        for i, op in incoming[j]:
            if i in pos or all(back(op, v, need[j]) is NEVER for v in (False, True)):
                continue
            n = pos[j]
            if op[0] in ("call", "predicate", "visit"):
                if n > 0 and op[1] in plan[n-1][1]:
                    n -= 1
                else:
                    require(n < len(plan) and op[1] in plan[n][0], "unknown suffix", i, op)
            pos[i] = n
            todo.append(i)
    return {i: (h, pos.get(i, 0)) for i, h in need.items()}

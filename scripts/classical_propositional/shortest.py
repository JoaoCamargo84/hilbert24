"""Exact lengths for an Annals proof over a finite list of unit-free formulas.

Use solve(sequent, pairs, edges, full=..., mix=...). Formulas and sites use
g6_image's convention. pairs[i] gives the two sites of vertices 2*i, 2*i+1.
Edges are unordered pairs of vertex indices. As in G6, a genuine Annals
proof is the input promise. A rejected image returns None.

Lean proves a finite bottom-up recurrence in LKStarShortestAnswer. This
independent implementation orders the work by excess above the root
bound and requests only the premise contexts of an actual target.
It attaches a witness in lk_weak syntax to each retained drawing.
"""

from dataclasses import dataclass
from functools import cache
from itertools import product

if __package__:
    from . import lk_weak as w
    from .g6_image import recognize_mix
else:
    import lk_weak as w
    from g6_image import recognize_mix


@dataclass(frozen=True)
class Result:
    length: int
    proof: tuple
    weak_with_mix: int
    core_mixes: int
    ceiling: int


def _formula(a):
    if isinstance(a, int):
        if not a:
            raise ValueError("zero is not a literal")
        return w.lit(abs(a), a > 0)
    op, l, r = a
    return ({"&": "and", "|": "or"}[op], _formula(l), _formula(r))


def _depth(a):
    if isinstance(a, int):
        return None
    if a[0] == "&":
        return 0
    return min((d + 1 for d in map(_depth, a[1:]) if d is not None), default=None)


def _score(seq, sites, edges):
    """Recover the score from induced components, separately for each copy."""
    nb = [set() for _ in sites]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)

    def visit(f, vs, i):
        if not vs:
            return 0
        if isinstance(f, int):
            return 2 * (len(vs) - 1)
        op, l, r = f
        left = {v for v in vs if sites[v][i] == 0}
        right = vs - left
        if op == "|":
            return (bool(left) + bool(right)
                    + visit(l, left, i+1) + visit(r, right, i+1))
        unseen = set(vs)
        cost = -2
        while unseen:
            component = {unseen.pop()}
            stack = list(component)
            while stack:
                fresh = nb[stack.pop()] & unseen
                unseen -= fresh
                component.update(fresh)
                stack.extend(fresh)
            cost += 3 + visit(l, component & left, i+1) + visit(r, component & right, i+1)
        return cost

    return sum(visit(f, {j for j, s in enumerate(sites) if s[0] == i}, 1)
               for i, f in enumerate(seq))


def _key(proof):
    """Preserve the entire lax drawing, including both ends of every dead wire."""
    _, tokens, edges = w.lax(proof)
    labels = {}
    for wire, _ in tokens:
        if wire not in labels:
            labels[wire] = len(labels)
    names = {(wire, s): 2 * i + s for wire, i in labels.items() for s in (0, 1)}
    return (tuple(tokens[v] for v in names),
            frozenset(frozenset(names[v] for v in edge) for edge in edges))


def _split(ctx):
    for bits in product((False, True), repeat=len(ctx)):
        yield (tuple(a for a, b in zip(ctx, bits) if b),
               tuple(a for a, b in zip(ctx, bits) if not b))


def _tables(full, mix):
    @cache
    def literal_set(f):
        if f[0] == "lit":
            return frozenset([f])
        return literal_set(f[1]) | literal_set(f[2])

    @cache
    def layer(ctx, e):
        # Every recursive call decreases len(ctx) - 1 + e.
        if not ctx or len(ctx) + e < 2:
            return ()
        leaves = frozenset().union(*(literal_set(f) for _, f in ctx))
        if not any(w.neg(a) in leaves for a in leaves):
            return ()
        # A single witness per labelled drawing and exact length suffices.
        states = {}
        for proof in generate(ctx, e):
            states.setdefault(_key(proof), proof)
        return tuple(states.values())

    def generate(ctx, e):
        if e == 0 and len(ctx) == 2:
            (x, a), (y, b) = ctx
            if w.neg(a) == b:
                if a[0] == "lit":
                    yield ("ax", x, y, a) if a[2] else ("ax", y, x, b)
                elif full:
                    yield ("ax", x, y, a)
        for i, (x, f) in enumerate(ctx):
            side = ctx[:i] + ctx[i+1:]
            for t in layer(side, e):
                yield ("W", x, f, t)
            if e == 0:
                continue
            l, r = x+(0,), x+(1,)
            if f[0] == "or":
                for t in layer(tuple(sorted(side + ((l, f[1]),))), e-1):
                    yield ("or0", x, l, f[2], t)
                for t in layer(tuple(sorted(side + ((r, f[2]),))), e-1):
                    yield ("or1", x, f[1], r, t)
                if e >= 2:
                    for t in layer(tuple(sorted(side + ((l, f[1]), (r, f[2])))), e-2):
                        yield ("or2", x, l, r, t)
            if e >= 2 and (full or f[0] != "or"):
                u, v = x+(2,), x+(3,)
                for t in layer(tuple(sorted(side + ((u, f), (v, f)))), e-2):
                    yield ("C", x, u, v, t)
            if f[0] == "and":
                for a, b in _split(side):
                    left = tuple(sorted(a + ((l, f[1]),)))
                    right = tuple(sorted(b + ((r, f[2]),)))
                    for j in range(e):
                        for p in layer(left, j):
                            for q in layer(right, e-1-j):
                                yield ("and", x, l, p, r, q)
        if mix:
            # Interchanging the premises of Mix just renames the wires.
            for a, b in _split(ctx[1:]):
                if b:
                    for j in range(e+1):
                        for p in layer(ctx[:1]+a, j):
                            for q in layer(b, e-j):
                                yield ("mix", p, q)

    return layer


def solve(sequent, pairs, edges, *, full, mix):
    """Return a minimum, one witness, and the graph parameters, or None.

    Addresses in the returned witness begin with the root number.
    A single weakening costs one regardless of the size of its formula.
    """
    seq = tuple(sequent)
    pairs = tuple(tuple(pair) for pair in pairs)
    if any(len(pair) != 2 for pair in pairs):
        raise ValueError("each wire must have exactly two endpoints")
    sites = [tuple(s) for pair in pairs for s in pair]
    edges = tuple(tuple(edge) for edge in edges)
    image = recognize_mix(seq, sites, edges)
    if not image.image.join_ok or (not mix and not image.weak_and_full_mixfree):
        return None
    ctx = tuple(((i,), _formula(f)) for i, f in enumerate(seq))

    def token(v):
        return divmod(v, 2)

    tips = {token(j): ((s[0],), s[1:]) for j, s in enumerate(sites)}
    goal = (dict(ctx), tips, {frozenset(map(token, edge)) for edge in edges})
    base = len(seq) - 1
    m = base + _score(seq, sites, edges)
    b = len(sites)//2 - 1 - image.joins
    bound = m
    if b and not mix:
        d = min(v for v in map(_depth, seq) if v is not None)
        bound += 3*b + 2*d
    first = max(1, base) if full else m + (0 if mix else b)
    if not mix and all(isinstance(f, int) or
                       (f[0] == "&" and all(isinstance(a, int) for a in f[1:]))
                       for f in seq):
        # Shallow.layer_lower applies even when its bound is not tight.
        tops = sum(not isinstance(f, int) for f in seq)
        first = max(first, base + 3*(image.joins + b) - 2*tops)
    table = _tables(full, mix)
    try:
        for n in range(first, bound+1):
            for t in table(ctx, n-base):
                if w.iso(goal, w.hub(t)):
                    if w.nodes(t) != n or w.conclusion(t, any_c=full) != goal[0]:
                        raise AssertionError("witness does not realize the requested length and target")
                    return Result(n, t, m, b, bound)
    finally:
        table.cache_clear()
    raise ValueError("no match within the proved ceiling, check the Annals input")

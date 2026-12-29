"""Hughes's cut elimination on unit-free couplings, for G8h. See docs/classical/propositional/hughes-and-mckinley.md.

A coupling is a Proof that may be empty and need not lift. A state is a
coupling with the positions of its cut roots, each carrying ('&', A, dual(A)).
The steps are those of Section 6 of Towards Hilbert's 24th problem.

  project            delete every couple with a token over one conjunct
  conjoin            conjunction of two couplings over a shared context
  compound, literal  the two reductions of a cut root
  insert             one insertion g[h/y], and insert_all the iterate g[h]
  collect            delete one couple at which skew lifting fails

encode is the input <X & Y>. separated inserts Y into X without projecting.
"""
from itertools import product
from typing import NamedTuple

if __package__:
    from .atomic_cut import Proof
    from .check_g8a import target
    from .compound_cut import disjoint, dual, hub, restrict, route
    from .unit_cut import decomposes, distinct, isomorphic, neighbours
else:
    from atomic_cut import Proof
    from check_g8a import target
    from compound_cut import disjoint, dual, hub, restrict, route
    from unit_cut import decomposes, distinct, isomorphic, neighbours


class State(NamedTuple):
    graph: Proof
    cuts: tuple


def literal(f):
    return isinstance(f, int)


def number(g):
    """Fresh integer names, since every step nests the old ones."""
    return g.rename({u: i for i, u in enumerate(g.site)})


def couples(g):
    seen = set()
    for u in g.site:
        if u not in seen:
            seen |= {u, g.mate[u]}
            yield frozenset((u, g.mate[u]))


def coupling(g):
    """Assert (C1) to (C4) and that no edge joins the two ends of a couple."""
    labels, edges = target(g.seq)
    assert g.mate.keys() == g.site.keys()
    for u, s in g.site.items():
        v = g.mate[u]
        assert u != v and g.mate[v] == u and labels[s] == -labels[g.site[v]]
        assert frozenset((u, v)) not in g.edges, 'an edge inside a couple'
    assert all(frozenset(g.site[u] for u in e) in edges for e in g.edges)
    assert decomposes(g), 'not a nicely coloured cograph'
    return g


def failing(g):
    """The couples at which (C5) fails."""
    _, edges = target(g.seq)
    around = {}
    for a, b in edges:
        around.setdefault(a, set()).add(b)
        around.setdefault(b, set()).add(a)
    nb = neighbours(g)
    return {frozenset((u, g.mate[u])) for u in g.site for z in around.get(g.site[u], ())
            if all(frozenset((g.site[v], z)) in edges for v in nb[u])}


def delete(g, couple):
    return restrict(g, g.site.keys() - couple)


def lax(g):
    return bool(hub(g).site)


# Projection and conjunction.

def project(g, z, side):
    """f1 or f2: keep the conjunct side of root z, with its address."""
    f = g.seq[z]
    assert f[0] == '&'
    dead = {u for u, s in g.site.items() if s[:2] == (z, 1-side)}
    h = restrict(g, {u for u in g.site if u not in dead and g.mate[u] not in dead})
    return h._replace(seq=g.seq[:z] + (f[1+side],) + g.seq[z+1:], site={
        u: (z, *s[2:]) if s[0] == z else s for u, s in h.site.items()})


def conjoin(f, g, z):
    """f and g share all roots except z, where they carry the two conjuncts."""
    assert f.seq[:z] == g.seq[:z] and f.seq[z+1:] == g.seq[z+1:]
    seq = f.seq[:z] + (('&', f.seq[z], g.seq[z]),) + f.seq[z+1:]
    a, b = (p.rename({u: (i, u) for u in p.site}) for i, p in enumerate((f, g)))
    site = {u: (z, i, *s[1:]) if s[0] == z else s
            for i, p in enumerate((a, b)) for u, s in p.site.items()}
    edges = {frozenset(e) for e in product(a.fibre(z), b.fibre(z))}
    return Proof(seq, site, a.mate | b.mate, a.edges | b.edges | edges)


def open_disjunction(g, z):
    f = g.seq[z]
    assert f[0] == '|'
    return g._replace(seq=g.seq[:z] + f[1:] + g.seq[z+1:], site={
        u: (z+s[1], *s[2:]) if s[0] == z else (s[0]+int(s[0] > z), *s[1:])
        for u, s in g.site.items()})


def weaken(g, z, f):
    """An unhit root f at position z."""
    return g._replace(seq=g.seq[:z] + (f,) + g.seq[z:], site={
        u: (s[0]+int(s[0] >= z), *s[1:]) for u, s in g.site.items()})


# Insertion.

def insert(g, y, h):
    """g[h/y]: h replaces the couple of y, and its tokens over the dual literal
    take the image and the neighbours of the mate of y."""
    z = g.site[y][0]
    seq, dead = g.seq, g.mate[y]
    assert literal(seq[z]) and h.seq == seq[:z] + (-seq[z],) + seq[z+1:]
    nb = neighbours(g)
    a = restrict(g, g.site.keys() - {y, dead}).rename({u: (0, u) for u in g.site})
    b = h.rename({u: (1, u) for u in h.site})
    port = b.fibre(z)
    edges = {frozenset((x, (0, v))) for x in port for v in nb[dead]}
    return Proof(seq, a.site | b.site | {x: g.site[dead] for x in port},
                 a.mate | b.mate, a.edges | b.edges | edges)


def drop(g, z):
    """Forget an unhit root."""
    assert not g.fibre(z)
    return g._replace(seq=g.seq[:z] + g.seq[z+1:], site={
        u: (s[0]-int(s[0] > z), *s[1:]) for u, s in g.site.items()})


def insert_all(g, z, h, order=lambda ys: ys):
    """g[h]: insert at every token over root z, one at a time."""
    todo = order(sorted(g.fibre(z), key=repr))
    while todo:
        y, todo = todo[0], todo[1:]
        g = insert(g, y, h)
        todo = [(0, u) for u in todo]
    return drop(g, z)


def insert_at_once(g, z, h):
    """The same coupling from one formula. Tokens are (0, u) and (1, y, u)."""
    hits = g.fibre(z)
    gone = {u for y in hits for u in (y, g.mate[y])}
    place = {(0, u): (0, u) for u in g.site if u not in gone}
    for y, u in product(hits, h.site):
        place[1, y, u] = (0, g.mate[y]) if h.site[u][0] == z else (1, y, u)
    nb = neighbours(g), neighbours(h)

    def near(p, q):
        if p[0] != q[0]:
            return False
        return q[1] in nb[0][p[1]] if p[0] == 0 else p[1] == q[1] and q[2] in nb[1][p[2]]

    keys = list(place)
    edges = frozenset(frozenset((u, v)) for i, u in enumerate(keys) for v in keys[:i]
                      if near(place[u], place[v]))
    site = {u: g.site[p[1]] if p[0] == 0 else h.site[p[2]] for u, p in place.items()}
    mate = {u: (0, g.mate[u[1]]) if u[0] == 0 else (1, u[1], h.mate[u[2]]) for u in keys}
    return drop(Proof(g.seq, site, mate, edges), z)


# The two reductions of a cut root.

def compound(g, z):
    """A cut on a & dual(a) becomes the two cuts on the components of a, at z
    and z+1. The disjunction may be either conjunct."""
    a, b = g.seq[z][1:]
    assert b == dual(a) and not literal(a)
    par = int(a[0] == '&')
    whole = open_disjunction(project(g, z, par), z)
    both = project(g, z, 1-par)
    for i in (0, 1):
        half = weaken(project(both, z, i), z+1-i, whole.seq[z+1-i])
        whole = conjoin(*((half, whole) if par else (whole, half)), z+i)
        whole = number(whole)
    return whole


def literal_cut(g, z, side, order=None):
    """side 0 is f1[f2] and side 1 is f2[f1]."""
    f = [project(g, z, i) for i in (side, 1-side)]
    if order is not None:
        return insert_all(f[0], z, f[1], order)
    return insert_at_once(f[0], z, f[1])


def encode(x, a, y, b):
    """<X & Y>, with the residual roots of atomic_cut.cut and the cut root last."""
    assert y.seq[b] == dual(x.seq[a])
    m, n = len(x.seq)-1, len(y.seq)-1
    seq = x.seq[:a] + x.seq[a+1:] + y.seq[:b] + y.seq[b+1:] + (('&', x.seq[a], y.seq[b]),)
    left = [(m+n, 0) if i == a else (i-int(i > a),) for i in range(m+1)]
    right = [(m+n, 1) if i == b else (m+i-int(i > b),) for i in range(n+1)]
    g = route(disjoint(x, y), seq, left + right)
    cross = {frozenset(((0, u), (1, v))) for u, v in product(x.fibre(a), y.fibre(b))}
    return State(g._replace(edges=g.edges | cross), (m+n,))


def separated(x, a, y, b, side):
    """Insert without projecting. side 0 copies y, as atomic_cut.cut with copy=1."""
    f, m, n = x.seq[a], len(x.seq)-1, len(y.seq)-1
    assert literal(f) and y.seq[b] == -f
    rest = x.seq[:a] + x.seq[a+1:] + y.seq[:b] + y.seq[b+1:]
    left = route(x, rest + (f,), [(m+n,) if i == a else (i-int(i > a),) for i in range(m+1)])
    right = route(y, rest + (-f,), [(m+n,) if i == b else (m+i-int(i > b),)
                                    for i in range(n+1)])
    g, h = (right, left) if side else (left, right)
    return insert_at_once(g, m+n, h)


# States.

def connectives(f):
    return 0 if literal(f) else 1 + connectives(f[1]) + connectives(f[2])


def rank(f):
    """The number of & and of | below some &, as in Theorem 6.3."""
    if literal(f):
        return 0
    return connectives(f) if f[0] == '&' else rank(f[1]) + rank(f[2])


def measure(s):
    return sum(map(rank, s.graph.seq))


def reductions(s):
    """Every reduction step, as (cut, side or None, next state)."""
    for z in s.cuts:
        rest = [c for c in s.cuts if c != z]
        if literal(s.graph.seq[z][1]):
            cuts = tuple(c-int(c > z) for c in rest)
            for side in (0, 1):
                yield z, side, State(number(literal_cut(s.graph, z, side)), cuts)
        else:
            cuts = tuple(sorted([z, z+1] + [c+int(c > z) for c in rest]))
            yield z, None, State(number(compound(s.graph, z)), cuts)


def collections(s):
    for c in failing(s.graph):
        yield s._replace(graph=delete(s.graph, c))


def results(s, *, early=False, limit=None):
    """The hubs of all cut-free couplings, one per isomorphism class. With early
    the hub is taken before every step, otherwise only at the end. None if a
    coupling has more than limit couples."""
    level = [s]
    while level[0].cuts:
        new = [t for u in level for _, _, t in reductions(
            u._replace(graph=hub(u.graph)) if early else u)]
        if limit is not None and any(len(t.graph.site) > 2*limit for t in new):
            return None
        by_cuts = {}
        for t in new:
            by_cuts.setdefault((t.graph.seq, t.cuts), []).append(t.graph)
        level = [State(g, k) for (_, k), gs in by_cuts.items() for g in distinct(gs)]
    return distinct([hub(t.graph) for t in level])

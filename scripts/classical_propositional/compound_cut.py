"""Graph experiment for G8b. Positions distinguish equal formula occurrences."""
from itertools import product

if __package__:
    from .atomic_cut import Proof, cut
    from .check_g8a import target
else:
    from atomic_cut import Proof, cut
    from check_g8a import target


def dual(f):
    if isinstance(f, int):
        return -f
    op, a, b = f
    return ('|' if op == '&' else '&', dual(a), dual(b))


def restrict(g, vs):
    return Proof(g.seq, {u: g.site[u] for u in g.site if u in vs},
                 {u: g.mate[u] for u in vs}, frozenset(e for e in g.edges if e <= vs))


def hub(g):
    """Greatest subcoupling with skew lifts. Delete both ends on any failure."""
    _, edges = target(g.seq)
    vs = set(g.site)
    while True:
        dead = set()
        for u in vs:
            for e in edges:
                if g.site[u] not in e:
                    continue
                z, = e - {g.site[u]}
                if not any(frozenset((u, v)) in g.edges and
                           frozenset((g.site[v], z)) not in edges for v in vs):
                    dead.update((u, g.mate[u]))
        if not dead:
            return restrict(g, vs)
        vs -= dead


def disjoint(l, r):
    n = len(l.seq)
    a, b = (p.rename({u: (i, u) for u in p.site}) for i, p in enumerate((l, r)))
    return Proof(l.seq + r.seq, a.site | {u: (n+z, *s) for u, (z, *s) in b.site.items()},
                 a.mate | b.mate, a.edges | b.edges)


def route(g, seq, destinations):
    """Reindex, weaken, contract or prefix paths, with fixed destinations."""
    assert len(destinations) == len(g.seq)
    return g._replace(seq=tuple(seq), site={
        u: (*destinations[z], *s) for u, (z, *s) in g.site.items()})


def cells(p, z):
    """Connected components over the root, including isolated literal hits."""
    unseen = p.fibre(z)
    while unseen:
        vs = {unseen[0]}
        while True:
            old = len(vs)
            for e in p.edges:
                if vs & e:
                    vs |= e
            if len(vs) == old:
                break
        yield vs
        unseen = [u for u in unseen if u not in vs]


def open_root(p, z):
    a, b = p.seq[z][1:]
    seq = p.seq[:z] + (a, b) + p.seq[z+1:]
    sites = {u: (z+s[0], *s[1:]) if r == z else (r+int(r > z), *s)
             for u, (r, *s) in p.site.items()}
    return Proof(seq, sites, p.mate, frozenset(
        e for e in p.edges if len({sites[u][0] for u in e}) == 1))


def split(p, z):
    """Remove a tensor and take a partition closed under roots and mates."""
    q = open_root(p, z)
    part = {z}
    while True:
        old = len(part)
        part.update([q.site[q.mate[u]][0] for u, (i, *_) in q.site.items() if i in part])
        if len(part) == old:
            break
    if z+1 in part:
        return None

    def half(t, roots):
        tail = [i for i in range(len(q.seq)) if i in roots and i != t]
        rows = [t] + tail
        g = restrict(q, {u for u, s in q.site.items() if s[0] in roots})
        h = route(g, [q.seq[i] for i in rows],
                  [(rows.index(i),) if i in roots else () for i in range(len(q.seq))])
        return h, [i-int(i > z) for i in tail]

    return half(z, part), half(z+1, set(range(len(q.seq))) - part)


def eliminate(x, a, y, b, *, copy=1, reverse=False, check=lambda g: None):
    """Keep original residual order. reverse switches the two principal cuts."""
    def one(l, i, r, j):
        f = l.seq[i]
        assert dual(f) == r.seq[j]
        seq = l.seq[:i] + l.seq[i+1:] + r.seq[:j] + r.seq[j+1:]
        if isinstance(f, int):
            g = cut(l, i, r, j, copy=copy)
        elif not l.fibre(i) or not r.fibre(j):
            if not l.fibre(i) and (copy or r.fibre(j)):
                g = route(l, seq, [(k-int(k > i),) for k in range(len(l.seq))])
            else:
                g = route(r, seq, [(len(l.seq)-1+k-int(k > j),) for k in range(len(r.seq))])
        elif f[0] == '|':
            h = one(r, j, l, i)
            g = route(h, seq, [((len(l.seq)-1+k) % len(seq),) for k in range(len(seq))])
        else:
            g = sweep(l, {i}, r, j)
        assert g.seq == seq
        check(g)
        return g

    def sweep(p, marks, r, j):
        result = visit(p, marks, r, j)
        assert result.seq == (tuple(f for i, f in enumerate(p.seq) if i not in marks)
                              + r.seq[:j] + r.seq[j+1:])
        check(result)
        return result

    def visit(p, marks, r, j):
        keep = [i for i in range(len(p.seq)) if i not in marks]
        delta = r.seq[:j] + r.seq[j+1:]
        seq = tuple(p.seq[i] for i in keep) + delta
        extra = [(i+len(keep),) for i in range(len(delta))]
        if not marks:
            return route(p, seq, [(i,) for i in keep])

        # Invert a context disjunction or split a contraction.
        for z, f in enumerate(p.seq):
            par = not isinstance(f, int) and f[0] == '|'
            if par:
                q = open_root(p, z)
            else:
                parts = list(cells(p, z))
                if len(parts) <= 1:
                    continue
                q = p._replace(seq=p.seq[:z] + (f,) + p.seq[z:], site={
                    u: (k+int(k > z or (k == z and u not in parts[0])), *s)
                    for u, (k, *s) in p.site.items()})
            roots = list(range(len(p.seq)))
            roots.insert(z, z)
            m = {k for k, t in enumerate(roots) if t in marks}
            out = sweep(q, m, r, j)
            paths = [(keep.index(t), k-z) if par and t == z else (keep.index(t),)
                     for k, t in enumerate(roots) if k not in m]
            return route(out, seq, paths + extra)

        for z, f in enumerate(p.seq):
            if isinstance(f, int) or not p.fibre(z):
                continue
            sides = split(p, z)
            if not sides:
                continue
            halves, mappings = [], []
            for q, tail in sides:
                m = {k+1 for k, t in enumerate(tail) if t in marks}
                halves.append(sweep(q, m, r, j))
                mappings.append([(keep.index(t),) for t in tail if t not in marks] + extra)
            l, t = halves
            lm, tm = mappings
            if z not in marks:
                index = keep.index(z)
                g = route(disjoint(l, t), seq,
                          [(index, 0)] + lm + [(index, 1)] + tm)
                edges = frozenset(frozenset(((0, u), (1, v)))
                                  for u, v in product(l.fibre(0), t.fibre(0)))
                return hub(g._replace(edges=g.edges | edges))

            # A principal factor always runs both smaller cuts. If an
            # earlier substitution erased an input, one() handles that
            # unhit port with the ordinary erasure rule.
            neg = open_root(r, j)
            if reverse:
                l, t, lm, tm = t, l, tm, lm
            mid = one(l, 0, neg, j + int(reverse))
            result = one(t, 0, mid, len(lm) + j)
            return route(result, seq, tm + lm + extra)
        raise ValueError('No splitting tensor for a live mark')

    return one(x, a, y, b)

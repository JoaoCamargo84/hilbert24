"""Graph calculus for cuts with formula units. See docs/classical/propositional/cut-elimination.md.

Sites, positions and residual order follow atomic_cut and compound_cut. The
constants are T and F of check_g7. A vertex without an entry in mate is a
singleton at T. No vertex may map to F.

Policies: the full image permits every multiplicity at a live T slice.
The weak image permits one, reached by the extra move twin/collapse.
"""
from itertools import combinations, product

if __package__:
    from .atomic_cut import Proof
    from .check_g7 import T, F, graph_of, validate as annals
    from .compound_cut import cells, open_root, route
    from .g7c_image import recognize as g7c
    from .g7d_weak import dual, tensor
else:
    from atomic_cut import Proof
    from check_g7 import T, F, graph_of, validate as annals
    from compound_cut import cells, open_root, route
    from g7c_image import recognize as g7c
    from g7d_weak import dual, tensor


def literal(f):
    return isinstance(f, int)


def proof(seq, sites, pairs=(), edges=()):
    """Vertices are numbered by their position in sites."""
    mate = {u: v for a, b in pairs for u, v in ((a, b), (b, a))}
    return Proof(tuple(seq), dict(enumerate(sites)), mate, frozenset(map(frozenset, edges)))


def colours(g):
    """Singletons, and pairs with the positive end first."""
    labels, _ = graph_of(g.seq)
    return tuple((u, g.mate[u]) if u in g.mate else (u,) for u, s in g.site.items()
                 if u not in g.mate or (literal(labels[s]) and labels[s] > 0))


def data(g):
    return g.site, colours(g), set(g.edges)


def validate(g, exhaustive=14):
    """Every condition on an Annals proof. The independent G7 checker searches
    all induced paths and matchings, so larger graphs are decomposed instead."""
    assert g.mate.keys() <= g.site.keys() and all(g.mate[g.mate[u]] == u for u in g.mate)
    if len(g.site) <= exhaustive:
        annals(graph_of(g.seq), data(g))
        return g
    labels, links = graph_of(g.seq)
    assert set(g.site.values()) <= labels.keys()
    for c in colours(g):
        atoms = tuple(labels[g.site[u]] for u in c)
        assert atoms == (T,) or len(c) == 2 and literal(atoms[1]) and atoms[0] == -atoms[1]
    assert sum(map(len, colours(g))) == len(g.site)
    around = {}
    for a, b in links:
        around.setdefault(a, set()).add(b)
        around.setdefault(b, set()).add(a)
    nb = neighbours(g)
    assert all(frozenset((g.site[u], g.site[v])) in links for u, v in g.edges)
    assert all(any(frozenset((g.site[v], z)) not in links for v in nb[u])
               for u in g.site for z in around.get(g.site[u], ()))
    assert decomposes(g)
    return g


def reach(vs, near):
    """Connected components of vs for the relation near."""
    vs = set(vs)
    while vs:
        part, new = set(), {next(iter(vs))}
        while new:
            part |= new
            vs -= new
            new = {v for u in new for v in near(u) if v in vs}
        yield part


def decomposes(g):
    """Build the graph from its colours by unions and by joins of parts without
    a common colour. This holds exactly for the cographs in which no nonempty
    union of colours induces a matching, by the splitting theorem."""
    nb = neighbours(g)
    mate = {u: {g.mate[u]} if u in g.mate else set() for u in g.site}
    todo = [set(g.site)] if g.site else []
    while todo:
        vs = todo.pop()
        blocks = list(reach(vs, lambda u: nb[u] | mate[u]))
        if len(blocks) > 1:
            todo += blocks
            continue
        joined = [k for k in reach(vs, nb.get) if len(k) > 1]
        if not joined:
            continue
        for k in joined:
            sides = {u: i for i, c in enumerate(reach(k, lambda u: k - nb[u])) for u in c}
            blocks = [b for b in reach(vs, lambda u: mate[u] | {
                v for v in nb[u] if u not in k or sides[u] == sides.get(v)}) if b & k]
            if len(blocks) > 1:
                todo += [blocks[0], vs - blocks[0]]
                break
        else:
            return False
    return True


def image(g):
    return g7c(g.seq, data(g))


def decide(g, *, full, mix=True):
    """The verified tests of G7d for LK*W and full LK, with or without Mix."""
    r = image(g)
    return (r.join_ok and (full or r.unit_ok)
            and (mix or any(map(tensor, g.seq)) or r.pairs+r.singles == 1))


def rename(g, f):
    return Proof(g.seq, {f[u]: s for u, s in g.site.items()},
                 {f[u]: f[v] for u, v in g.mate.items()},
                 frozenset(frozenset(f[u] for u in e) for e in g.edges))


def restrict(g, vs):
    return Proof(g.seq, {u: s for u, s in g.site.items() if u in vs},
                 {u: v for u, v in g.mate.items() if u in vs},
                 frozenset(e for e in g.edges if e <= vs))


def neighbours(g):
    nb = {u: set() for u in g.site}
    for u, v in g.edges:
        nb[u].add(v)
        nb[v].add(u)
    return nb


def hub(g):
    """Greatest union of colours with skew lifts. A singleton dies alone."""
    _, edges = graph_of(g.seq)
    around = {}
    for e in edges:
        a, b = e
        around.setdefault(a, set()).add(b)
        around.setdefault(b, set()).add(a)
    nb, vs = neighbours(g), set(g.site)
    while True:
        dead = {u for u in vs for z in around.get(g.site[u], ())
                if all(frozenset((g.site[v], z)) in edges for v in nb[u] & vs)}
        if not dead:
            return restrict(g, vs)
        vs -= dead | {g.mate[u] for u in dead if u in g.mate}


def disjoint(l, r):
    n = len(l.seq)
    a, b = (rename(p, {u: (i, u) for u in p.site}) for i, p in enumerate((l, r)))
    return Proof(l.seq + r.seq, a.site | {u: (n+z, *s) for u, (z, *s) in b.site.items()},
                 a.mate | b.mate, a.edges | b.edges)


def residual(x, a, y, b):
    """Injective placement of both contexts, recording the erased roots."""
    n = len(x.seq)-1
    return (x.seq[:a]+x.seq[a+1:]+y.seq[:b]+y.seq[b+1:],
            [(i-int(i > a),) if i != a else None for i in range(len(x.seq))],
            [(n+i-int(i > b),) if i != b else None for i in range(len(y.seq))])


def literal_cut(x, a, y, b, *, copy=1):
    """One copy of the side copy per opposite hit. Each copied colour is fresh.
    A copied singleton remains one vertex. The survivors of a dead cut are the
    contexts of an unhit side. copy picks the discarded side when both are blank.
    """
    assert copy in (0, 1) and literal(x.seq[a]) and x.seq[a] == -y.seq[b]
    side = ((x, a), (y, b)) if copy else ((y, b), (x, a))
    (l, i), (r, j) = side
    seq, *maps = residual(x, a, y, b)
    lm, rm = maps if copy else maps[::-1]
    hits, ports = l.fibre(i), r.fibre(j)
    if hits and not ports:
        return literal_cut(x, a, y, b, copy=1-copy)
    site, mate, origin = {}, {}, {}
    for u, (z, *s) in l.site.items():
        if z != i and l.mate.get(u) not in hits:
            origin['old', u] = 0, u, None
            site['old', u] = (*lm[z], *s)
            if u in l.mate:
                mate['old', u] = 'old', l.mate[u]
    for h, (u, (z, *s)) in product(hits, r.site.items()):
        # The end v of the copied colour lies at the port of r or in its context.
        key = 'new', h, u
        if z == j:
            v = l.mate[h]
            origin[key] = 0, v, None
            site[key] = (*lm[l.site[v][0]], *l.site[v][1:])
        else:
            origin[key] = 1, u, h
            site[key] = (*rm[z], *s)
        if u in r.mate:
            mate[key] = 'new', h, r.mate[u]
    edges = {frozenset((u, v)) for u, v in combinations(site, 2)
             if origin[u][0] == origin[v][0] and origin[u][2] == origin[v][2]
             and frozenset((origin[u][1], origin[v][1])) in (r if origin[u][0] else l).edges}
    return Proof(seq, site, mate, frozenset(edges))


def split(p, z):
    """Remove a tensor and take a partition closed under roots and colours."""
    q = open_root(p, z)
    part = {z}
    while True:
        old = len(part)
        part.update([q.site[q.mate[u]][0] for u, (i, *_) in q.site.items()
                     if i in part and u in q.mate])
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


def erase(x, a, y, b, keep):
    """Restore the other residual context by weakening. The kept port is blank."""
    seq, *maps = residual(x, a, y, b)
    p, i = ((x, a), (y, b))[keep]
    assert not p.fibre(i), 'a live port cannot be removed'
    return route(p, seq, [m if m else () for m in maps[keep]])


def eliminate(x, a, y, b, *, copy=1, reverse=False, check=lambda g: None):
    """copy orients literals and picks the side lost at two blank ports.
    reverse switches the two principal cuts. Constants need no further rule,
    since F is always blank.
    """
    def one(l, i, r, j):
        f = l.seq[i]
        assert dual(f) == r.seq[j]
        seq = residual(l, i, r, j)[0]
        if literal(f):
            g = literal_cut(l, i, r, j, copy=copy)
        elif not l.fibre(i) or not r.fibre(j):
            g = erase(l, i, r, j, 0 if not l.fibre(i) and (copy or r.fibre(j)) else 1)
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
        for z, f in enumerate(p.seq):
            par = isinstance(f, tuple) and f[0] == '|'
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
            if not isinstance(f, tuple) or not p.fibre(z):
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
            neg = open_root(r, j)
            if reverse:
                l, t, lm, tm = t, l, tm, lm
            mid = one(l, 0, neg, j + int(reverse))
            result = one(t, 0, mid, len(lm) + j)
            return route(result, seq, tm + lm + extra)
        raise ValueError('No splitting tensor for a live mark')

    return one(x, a, y, b)


def twins(g):
    """Classes of singletons with the same site and the same neighbours."""
    nb, blocks = neighbours(g), {}
    for u, s in g.site.items():
        if u not in g.mate:
            blocks.setdefault((s, frozenset(nb[u])), []).append(u)
    return list(blocks.values())


def collapse(g, pick=lambda block: block[0]):
    """The extra LK*W move, iterated until one vertex per truth slice remains."""
    drop = {u for block in twins(g) for u in block if u != pick(block)}
    return restrict(g, g.site.keys() - drop)


def signature(g):
    """Colour refinement from the sites. Isomorphic proofs have equal totals."""
    nb = neighbours(g)
    c = {u: (s, g.site.get(g.mate.get(u))) for u, s in g.site.items()}
    for _ in range(4):
        c = {u: hash((c[u], c.get(g.mate.get(u)),
                      tuple(sorted([hash(c[v]) for v in nb[u]])))) for u in c}
    return nb, c, (g.seq, len(g.edges), tuple(sorted(c.values())))


def isomorphic(x, y):
    """An exact vertex bijection over the fixed target, including repeated sites."""
    return bijection(x, signature(x), y, signature(y))


def bijection(x, sx, y, sy):
    (a, c, total), (b, d, other) = sx, sy
    if total != other:
        return False
    possible = {}
    for v in y.site:
        possible.setdefault(d[v], []).append(v)
    order = sorted(x.site, key=lambda u: len(possible[c[u]]))

    def search(m, used, k):
        while k < len(order) and order[k] in m:
            k += 1
        if k == len(order):
            return True
        u = order[k]
        for v in possible[c[u]]:
            new = {u: v}
            if (u in x.mate) != (v in y.mate):
                continue
            if u in x.mate:
                new[x.mate[u]] = y.mate[v]
            if used & set(new.values()) or any(x.site[q] != y.site[w] or c[q] != d[w]
                                               for q, w in new.items()):
                continue
            both = {**m, **new}
            if all((q in a[s]) == (both[q] in b[w]) for s, w in new.items() for q in both):
                if search(both, used | set(new.values()), k+1):
                    return True
        return False
    return search({}, set(), 0)


def distinct(gs):
    """One proof per isomorphism class, in order of appearance."""
    found, order = {}, []
    for g in gs:
        s = signature(g)
        block = found.setdefault(s[2], [])
        if not any(bijection(g, s, h, t) for h, t in block):
            block.append((g, s))
            order.append(g)
    return order


def parts(p, first=()):
    """Hit roots joined by colours. Roots in first are listed even if blank."""
    todo = {s[0] for s in p.site.values()} | set(first)
    link = {(p.site[u][0], p.site[v][0]) for u, v in p.mate.items()}
    while todo:
        part = {min(todo)}
        while True:
            new = {j for i, j in link if i in part} - part
            if not new:
                break
            part |= new
        todo -= part
        yield frozenset(part)


def premise(q, roots, head=()):
    """The part of q over the given roots, with the roots in head first."""
    rows = [*head, *(i for i in sorted(roots) if i not in head)]
    g = restrict(q, {u for u, s in q.site.items() if s[0] in roots})
    return route(g, [q.seq[i] for i in rows],
                 [(rows.index(i),) if i in roots else () for i in range(len(q.seq))]), rows


def divisions(blocks):
    """Every way to send the blocks to the left or to the right."""
    for sides in product((0, 1), repeat=len(blocks)):
        yield tuple(frozenset().union(*(b for b, s in zip(blocks, sides) if s == k))
                    for k in (0, 1))


def outcomes(x, a, y, b):
    """One proof per class reached by the full calculation.

    All orientations, principal orders, legal erasures and sequentializations
    are followed. Contractions and disjunctions are opened first, as both are
    invertible for the sweep. Exponential, so only small inputs are practical.
    """
    def one(l, i, r, j):
        f, seq = l.seq[i], residual(l, i, r, j)[0]
        assert dual(f) == r.seq[j]
        blank = [k for k, (p, z) in enumerate(((l, i), (r, j))) if not p.fibre(z)]
        if blank:
            found = [erase(l, i, r, j, k) for k in blank]
        elif literal(f):
            found = [literal_cut(l, i, r, j, copy=c) for c in (1, 0)]
        elif f[0] == '|':
            n = len(l.seq)-1
            found = [route(h, seq, [((n+k) % len(seq),) for k in range(len(seq))])
                     for h in one(r, j, l, i)]
        else:
            found = sweep(l, frozenset({i}), r, j)
        assert found and all(g.seq == seq for g in found)
        return distinct(found)

    def sweep(p, marks, r, j):
        return distinct(visit(p, marks, r, j))

    def visit(p, marks, r, j):
        keep = [i for i in range(len(p.seq)) if i not in marks]
        delta = r.seq[:j] + r.seq[j+1:]
        seq = tuple(p.seq[i] for i in keep) + delta
        extra = [(i+len(keep),) for i in range(len(delta))]
        if not marks:
            yield route(p, seq, [(i,) for i in keep])
            return
        for z, f in enumerate(p.seq):
            par = isinstance(f, tuple) and f[0] == '|' and p.fibre(z)
            if par:
                q = open_root(p, z)
            else:
                blocks = list(cells(p, z))
                if len(blocks) <= 1:
                    continue
                q = p._replace(seq=p.seq[:z] + (f,) + p.seq[z:], site={
                    u: (k+int(k > z or (k == z and u not in blocks[0])), *s)
                    for u, (k, *s) in p.site.items()})
            roots = list(range(len(p.seq)))
            roots.insert(z, z)
            m = frozenset(k for k, t in enumerate(roots) if t in marks)
            paths = [(keep.index(t), k-z) if par and t == z else (keep.index(t),)
                     for k, t in enumerate(roots) if k not in m]
            for out in sweep(q, m, r, j):
                yield route(out, seq, paths + extra)
            return

        def child(q, roots, head, back):
            """Outcomes of a premise, and the place of its roots below."""
            h, rows = premise(q, roots, head)
            m = frozenset(k for k, i in enumerate(rows) if back(i) in marks and i not in head)
            tail = [(keep.index(back(i)),) for k, i in enumerate(rows)
                    if k not in m and i not in head]
            return sweep(h, m, r, j), tail + extra

        blocks = list(parts(p))
        if len(blocks) > 1:
            for sides in divisions(blocks[1:]):
                if not sides[1]:
                    continue
                (ls, lm), (ts, tm) = (child(p, s, (), lambda i: i)
                                      for s in (sides[0] | blocks[0], sides[1]))
                for l, t in product(ls, ts):
                    yield route(disjoint(l, t), seq, lm + tm)
        for z, f in enumerate(p.seq):
            if not isinstance(f, tuple) or not p.fibre(z):
                continue
            q = open_root(p, z)
            blocks = list(parts(q, (z, z+1)))
            left, right = (next(b for b in blocks if i in b) for i in (z, z+1))
            if left == right:
                continue
            for sides in divisions([b for b in blocks if b not in (left, right)]):
                (ls, lm), (ts, tm) = (child(q, s | b, (h,), lambda i: i-int(i > z))
                                      for s, b, h in zip(sides, (left, right), (z, z+1)))
                for l, t in product(ls, ts):
                    if z not in marks:
                        k = keep.index(z)
                        g = route(disjoint(l, t), seq, [(k, 0)] + lm + [(k, 1)] + tm)
                        new = frozenset(frozenset(((0, u), (1, v)))
                                        for u, v in product(l.fibre(0), t.fibre(0)))
                        yield hub(g._replace(edges=g.edges | new))
                        continue
                    # The sweeps below a mark leave its two operands first.
                    neg = open_root(r, j)
                    for flip in (0, 1):
                        (u, um), (v, vm) = ((l, lm), (t, tm))[::1-2*flip]
                        for mid in one(u, 0, neg, j+flip):
                            for out in one(v, 0, mid, len(um)+j):
                                yield route(out, seq, vm + um + extra)

    return one(x, a, y, b)


def encode(f, z):
    """Read T as z or not z with a new variable z. F becomes the dual tensor."""
    if f == T:
        return ('|', z, -z)
    if f == F:
        return ('&', -z, z)
    if literal(f):
        return f
    return (f[0], encode(f[1], z), encode(f[2], z))


def theta(g, z=99):
    """Encode a unit proof without units. Each singleton becomes a pair of twins."""
    names = {u: [u] if u in g.mate else [('+', u), ('-', u)] for u in g.site}
    site = {v: s if len(names[u]) == 1 else (*s, k)
            for u, s in g.site.items() for k, v in enumerate(names[u])}
    mate = dict(g.mate)
    for u, vs in names.items():
        if len(vs) == 2:
            mate[vs[0]], mate[vs[1]] = vs[1], vs[0]
    edges = {frozenset(e) for u, v in g.edges for e in product(names[u], names[v])}
    return Proof(tuple(encode(f, z) for f in g.seq), site, mate, frozenset(edges))

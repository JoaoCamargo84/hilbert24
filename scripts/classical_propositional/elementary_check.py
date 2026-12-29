"""Independent replay checks for the elementary machine.

This module does not use the scheduler, the redex interpreter, or a cut
procedure. It checks two consecutive states by equations on the incident
rows. A loss mask is checked against *all* balanced subsets in the test.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

if __package__:
    from .compound_cut import dual
    from .elementary_cut import Cell, Copies, ctx, ends, rank, edge
else:
    from compound_cut import dual
    from elementary_cut import Cell, Copies, ctx, ends, rank, edge


def groups(x, region):
    """Components of the original edge relation restricted to a subtree."""
    rest = set(region)
    while rest:
        group = set()
        queue = [rest.pop()]
        while queue:
            u = queue.pop()
            group.add(u)
            for pair in x.edges:
                if u in pair:
                    for v in pair & rest:
                        queue.append(v)
                        rest.remove(v)
        yield group


@lru_cache(maxsize=8192)
def chart(x):
    """Check paths, signs and every missing or spurious cross edge.
    Return the *original* tensor witness inputs, down to the leaves."""
    points = dict(x.sites)
    assert len(points) == len(x.sites)
    joins = []
    links = set()

    def descend(f, region, depth):
        if isinstance(f, int):
            for v in region:
                assert v and len(points[v]) == depth and (v > 0) == (f > 0)
            return
        op, a, b = f
        assert op in ('&', '|')
        for h in groups(x, region) if op == '&' else (region,):
            l = {v for v in h if points[v][depth] == 0}
            r = {v for v in h if points[v][depth] == 1}
            assert h == l | r
            if op == '&':
                assert l and r
                joins.append((frozenset(map(abs, l)), frozenset(map(abs, r))))
                links.update(edge(u, v) for u, v in product(l, r))
            descend(a, l, depth+1)
            descend(b, r, depth+1)
    descend(x.f, set(points), 0)
    assert links == x.edges
    return tuple(joins)


@lru_cache(maxsize=8192)
def row(xs, full=False):
    labels = {}
    for x in xs:
        chart(x)
        for u, path in x.sites:
            assert u not in labels
            f = x.f
            for i in path:
                f = f[1+i]
            labels[u] = f
    for u in labels:
        if full or -u in labels:
            assert labels[-u] == -labels[u]
    return ctx(xs)


@lru_cache(maxsize=256)
def survivor(bank):
    """The union definition. Enumeration occurs in the verifier only."""
    avoid = set(map(abs, bank[0].ends))
    obligations = tuple(p for x in bank[1:] for p in chart(x))
    wires = tuple(set(map(abs, ends(bank))))
    assert len(wires) <= 12
    live = set()
    for mask in product((False, True), repeat=len(wires)):
        keep = {v for v, yes in zip(wires, mask) if yes}
        if keep.isdisjoint(avoid) and all(bool(keep & a) == bool(keep & b)
                                          for a, b in obligations):
            live.update(keep)
    return frozenset(live)


@lru_cache(maxsize=16384)
def signature(t, proper=True):
    """Recompute the output banks. Every completing traversal also has
    live marks. Check that extra condition except in the divergence probe."""
    op, d, children = t
    if op in ('mix', 'tensor', 'swap', 'sum', 'par'):
        assert not d
    if not children:
        if op == 'val':
            l, r = d
            row(l+r)
            return ctx(l), ctx(r)
        if op == 'cut':
            n, l, r = d
            assert n >= rank(l[0].f) and dual(l[0].f) == r[0].f
            return row(l, True)[1:], row(r, True)[1:]
        if op == 'send':
            n, a, z, w = d
            assert n+1 >= rank(a) and z[0].f == dual(a)
            row(tuple(x for x, _ in w), True)
            assert all(x.f == a for x, m in w if m)
            if proper:
                assert all(x.sites for x, m in w if m)
            return tuple(x.f for x, m in w if not m), row(z, True)[1:]
        if op == 'zip':
            p, l, m = d
            assert ctx(l) == ctx(m)
            row(p+l+m)
            return ctx(p), ctx(l)
        if op == 'joint':
            l, r = d
            row(l+r, True)
            return (('&', l[0].f, r[0].f),), ctx(l[1:]+r[1:])
        assert op == 'loss'
        bank, dead = d
        assert dead <= set(map(abs, ends(bank))) and not dead & survivor(bank)
        return row(bank, True)[1:], ()
    l, a = signature(children[0], proper)
    if len(children) == 2:
        m, b = signature(children[1], proper)
        assert a == b
        if op == 'mix':
            return l+m, a
        f = ('&', l[0], m[0])
        if op == 'tensor':
            return (f,)+l[1:]+m[1:], a
        assert op == 'fire' and row(d[1], True) == (dual(f),)+a
        return l[1:]+m[1:], a
    assert len(children) == 1
    if op == 'swap':
        return a, l
    if op == 'route':
        w, order = d
        assert sorted(order) == list(range(len(w)))
        assert l == tuple(w[i][0].f for i in order if not w[i][1])
        return tuple(x.f for x, mark in w if not mark), a
    if op == 'pad':
        return d+l, a
    if op == 'par':
        return (('|', l[0], l[1]),)+l[2:], a
    if op == 'sum':
        assert l[0] == l[1]
        return l[1:], a
    if op == 'push':
        return l, row(d)+a
    if op == 'again':
        assert a == row(d[0])
        return l, a
    if op in ('dropL', 'dropR'):
        assert not a
        f, tail = d
        return (f,), row(tail)+l if op == 'dropL' else l+row(tail)
    if op == 'weave':
        p, d1, q, d2 = d
        assert len(l) == 1 and a == p+d1+q+d2 and d1 == d2
        return l+p+q, d1
    if op == 'wait':
        rev, n, p, delta, q, rho, y = d
        assert l == p+delta and a == (dual(y[0].f),)+delta and row(y, True)[1:] == q+rho
    else:
        assert op == 'seal'
        rev, p, delta, q, rho = d
        assert l == q+rho and a == p+delta+delta
    assert delta == rho
    return (q+p if rev else p+q), delta


def view(g, port, xs, ids):
    """Check the opening bijection at every original target occurrence."""
    assert set(ids) == set(g.site) and len(set(ids.values())) == len(ids)
    assert row(xs, True) == (g.seq[port],)+g.seq[:port]+g.seq[port+1:]
    sites = {u: (z, *s) for z, x in enumerate(xs) for u, s in x.sites}
    assert set(sites) == set(ids.values())
    for u, (r, *s) in g.site.items():
        assert sites[ids[u]] == (0 if r == port else r+int(r < port), *s)
        assert ids[g.mate[u]] == -ids[u]
    assert {frozenset(ids[u] for u in e) for e in g.edges} == {e for x in xs for e in x.edges}


def check_batch(b):
    """Verify all partial projections by expanding the inverse fibres."""
    l, r, rev, pending, g = b
    hits, tips = l[0].ends, r[0].ends
    assert pending <= hits and (not hits or tips)
    assert g.seq == ctx(r[1:]+l[1:] if rev else l[1:]+r[1:])
    vertices = set()
    links = set()
    for bank, offset, copies in [(l, len(r)-1 if rev else 0, [0]),
                                 (r, 0 if rev else len(l)-1, hits-pending)]:
        for i in copies:
            def clones(v):
                if not i and -v in hits:
                    return [(-v, u) for u in tips] if -v not in pending else []
                return [(i, v)]
            for j, x in enumerate(bank[1:]):
                for u, s in x.sites:
                    for v in clones(u):
                        assert g.site[v] == (j+offset, *s)
                        assert v not in vertices
                        vertices.add(v)
                for u, v in x.edges:
                    links.update(edge(s, t) for s, t in product(clones(u), clones(v)))
    assert set(g.site) == vertices == set(g.mate)
    assert all(g.mate[i, u] == (i, -u) for i, u in vertices)
    assert g.edges == links


def check_join(op, x, y, z):
    assert z.f == (op, x.f, y.f)
    assert z.sites == {(u, (i, *s)) for i, v in enumerate((x, y)) for u, s in v.sites}
    extra = {edge(u, v) for u, v in product(x.ends, y.ends)} if op == '&' else set()
    assert z.edges == x.edges | y.edges | extra
    if op == '&':
        assert x.sites and y.sites


def check_sum(x, y, z):
    assert x.f == y.f == z.f and x.ends.isdisjoint(y.ends)
    assert z.sites == x.sites | y.sites and z.edges == x.edges | y.edges


def inverse_tag(row_, bit):
    def old(v):
        assert (abs(v)-1) % 2 == bit
        return ((abs(v)-1)//2+1) * (1 if v > 0 else -1)
    return tuple(Cell(x.f, frozenset((old(u), s) for u, s in x.sites),
                      frozenset(frozenset(map(old, e)) for e in x.edges)) for x in row_)


def check_send(before, name, arg, after):
    n, a, z, w = before.data
    x, mark = w[0]
    op, data, ch = after
    if name in ('plugL', 'plugR', 'ax'):
        assert len(w) == 2 and op == 'val'
        assert tuple(m for _, m in w) == (name == 'plugL', name == 'plugR')
        u, = x.ends
        assert isinstance(x.f, int) and u > 0
        assert w[1][0].f == -x.f and w[1][0].ends == {-u}
        l, d = data
        if name == 'ax':
            assert l == (x, w[1][0]) and not ends(d)
        else:
            assert l == z[:1] and d == z[1:]
        return
    sub = (after,) if name == 'split' else ch
    assert all(s.op == 'send' and s.data[:3] == (n, a, z) for s in sub)
    p = sub[0].data[-1]
    if name == 'route':
        assert op == 'route' and data == (w, arg) and p == tuple(w[i] for i in arg)
    elif name == 'pad':
        assert op == 'pad' and not x.sites and not mark and p == w[1:] and data == (x.f,)
    elif name in ('add', 'split', 'par'):
        (b, u), (c, v) = p[:2]
        assert p[2:] == w[1:] and u == v == mark == (name == 'split')
        if name == 'par':
            assert op == 'par'
            check_join('|', b, c, x)
        else:
            assert op == ('send' if mark else 'sum') and b.ends == arg
            check_sum(b, c, x)
    else:
        q = sub[1].data[-1]
        assert name == op
        if name == 'mix':
            assert len(p) == arg and p+q == w
        else:
            assert name in ('tensor', 'fire') and mark == (op == 'fire')
            assert len(p)-1 == arg and not p[0][1] and not q[0][1] and p[1:]+q[1:] == w[1:]
            assert data == ((n, z) if mark else ())
            check_join('&', p[0][0], q[0][0], x)


def check_local(before, name, arg, after, stats):
    op, d, children = before
    out, data, ch = after
    if op == 'send':
        check_send(before, name, arg, after)
        return
    if op == 'cut':
        n, l, r = d
        if name in ('eraseL', 'eraseR'):
            assert out == 'val'
            if name == 'eraseL':
                assert not l[0].sites and data[0] == l[1:] and not ends(data[1])
            else:
                assert not r[0].sites and data[1] == r[1:] and not ends(data[0])
            return
        assert name in ('left', 'right') and l[0].sites and r[0].sites
        if name == 'right':
            assert out == 'swap'
            l, r = r, l
            after, = ch
        assert isinstance(l[0].f, int) or l[0].f[0] == '&'
        assert after.op == 'send' and after.data[:3] == (n-1, l[0].f, r)
        assert after.data[3] == ((l[0], True),) + tuple((x, False) for x in l[1:])
        return
    if op == 'joint':
        l, r = d
        if name == 'join':
            assert out == 'val' and data[1] == l[1:]+r[1:]
            check_join('&', l[0], r[0], data[0][0])
        else:
            assert (name, out) in (('brokenL', 'dropL'), ('brokenR', 'dropR'))
            assert data[0] == ('&', l[0].f, r[0].f)
            if name == 'brokenR':
                l, r = r, l
            loss, = ch
            assert not l[0].sites and data[1] == l[1:]
            assert loss.op == 'loss' and loss.data == (r, frozenset())
        return
    if op == 'loss':
        bank, dead = d
        head = set(map(abs, bank[0].ends))
        if name == 'delete':
            assert out == 'loss' and data == (bank, dead | {arg}) and arg not in dead
            if arg not in head:
                assert any((arg in a and b <= dead) or (arg in b and a <= dead)
                           for slot in bank[1:] for a, b in chart(slot))
                stats['propagated'] += 1
            else:
                stats['direct'] += 1
        else:
            live = survivor(bank)
            assert name == 'clear' and out == 'val' and not data[1]
            assert set(map(abs, ends(bank))) - dead == live
            stats['balanced_subsets_tested'] += 2 ** (len(ends(bank))//2)
            stats['independent_survivors'] += len(live)
            for x, y in zip(bank[1:], data[0], strict=True):
                assert y.sites == {(u, s) for u, s in x.sites if abs(u) in live}
                assert y.edges == {e for e in x.edges if all(abs(u) in live for u in e)}
        return
    if op == 'zip':
        p, a, b = d
        if name == 'nil':
            assert not a and not b and out == 'val' and data == (p, ())
        else:
            assert name == 'merge' and out == 'push'
            check_sum(a[0], b[0], data[0])
            assert ch[0].op == 'zip' and ch[0].data == (p, a[1:], b[1:])
        return
    assert all(s.op == 'val' for s in children)
    l, a = children[0].data
    if op in ('fire', 'mix', 'tensor'):
        r, b = children[1].data
        if op == 'mix':
            assert name == 'combine' and out == 'zip'
            p, u, v = data
            assert inverse_tag(p[:len(l)]+u, 0) == l+a
            assert inverse_tag(p[len(l):]+v, 1) == r+b
        elif op == 'tensor':
            assert name == 'rebuild' and out == 'weave' and ch[0].op == 'joint'
            assert data == (ctx(l[1:]), ctx(a), ctx(r[1:]), ctx(b))
            assert inverse_tag(ch[0].data[0], 0) == l+a and inverse_tag(ch[0].data[1], 1) == r+b
        else:
            n, z = d
            assert name in ('firstL', 'firstR') and out == 'wait' and ch[0].op == 'cut'
            rev = name == 'firstR'
            if rev:
                l, r, a, b = r, l, b, a
            assert data == (rev, n, ctx(l[1:]), ctx(a), ctx(r[1:]), ctx(b), r+b)
            assert ch[0].data[:2] == (n, l+a)
            j = ch[0].data[2]
            assert j[2:] == z[1:]
            check_join('|', j[rev], j[not rev], z[0])
            stats['first_default'] += int(not j[0].sites)
            stats['waiting_default'] += int(not j[1].sites)
        return
    if op == 'wait':
        rev, n, p, delta, q, rho, y = d
        assert name == 'second' and out == 'seal' and data == (rev, p, delta, q, rho)
        assert ch[0].op == 'cut' and ch[0].data == (n, y, (a[0],)+l+a[1:])
        stats['second_blank'] += int(not a[0].sites)
        stats['second_multiple'] += int(len(a[0].sites) > 1)
        return
    if op == 'seal':
        rev, p, delta, q, rho = d
        assert name == op and out == 'again' and ch[0].op == 'zip'
        pp, u, v = ch[0].data
        if rev:
            pp = pp[len(q):]+pp[:len(q)]
            u, v = v, u
        assert ctx(pp) == p+q and ctx(u) == delta and ctx(v) == rho
        assert l == pp[len(p):]+v and a == pp[:len(p)]+u+data[0]
        return
    if op == 'weave':
        assert name == 'weave' and out == 'zip'
        pp, u, v = data
        p, delta, q, rho = d
        assert pp[:1] == l and ctx(u) == delta and ctx(v) == rho
        assert a == pp[1:len(p)+1]+u+pp[len(p)+1:]+v
        return
    if op == 'again':
        assert name == 'again' and out == 'zip' and data == (l, a, d[0])
        return
    assert out == 'val'
    p, q = data
    if op == 'swap':
        assert name == 'swap' and (p, q) == (a, l)
    elif op == 'push':
        assert name == 'push' and p == l and q == (d[0],)+a
    elif op in ('dropL', 'dropR'):
        assert name == op and p == (Cell(d[0]),) and not a
        assert q == (d[1]+l if op == 'dropL' else l+d[1])
    elif op == 'route':
        assert name == 'returnRoute' and q == a
        w, order = d
        # Tickets contain *both* the original marked slot and its return.
        def tickets(indices, bank):
            unused = iter(bank)
            return Counter((w[i], None if w[i][1] else next(unused)) for i in indices)
        assert tickets(order, l) == tickets(range(len(w)), p)
    elif op == 'pad':
        assert name == 'returnPad' and p == (Cell(d[0]),)+l and a == q
    elif op == 'par':
        assert name == 'returnPar' and l[2:] == p[1:] and a == q
        check_join('|', l[0], l[1], p[0])
    else:
        assert op == 'sum' and name == 'returnAdd' and l[2:] == p[1:] and a == q
        check_sum(l[0], l[1], p[0])


def check_edge(before, event, after, stats, *, proper=True):
    path, name, arg = event
    if isinstance(before, Copies):
        assert name == 'copy' and not path and arg in before.pending
        assert after[:3] == before[:3] and after.pending == before.pending-{arg}
        old, new = before.partial, after.partial
        assert new.site.keys() - old.site.keys() == {(arg, v) for v in ends(before.r)}
        assert old.site.items() <= new.site.items() and old.mate.items() <= new.mate.items()
        assert old.edges == {e for e in new.edges if e <= old.site.keys()}
        check_batch(after)
        return
    assert signature(before, proper) == signature(after, proper)
    for k in path:
        assert before[:2] == after[:2] and len(before.children) == len(after.children)
        assert 0 <= k < len(before.children)
        for j in range(len(before.children)):
            if j != k:
                assert before.children[j] == after.children[j]
        before, after = before.children[k], after.children[k]
    assert signature(before, proper) == signature(after, proper)
    check_local(before, name, arg, after, stats)


def check_start(l, r, ev, t):
    assert not ev.path and dual(l[0].f) == r[0].f
    if ev.rule == 'chart':
        assert not isinstance(l[0].f, int)
        assert t.op == 'cut' and t.data == (rank(l[0].f), l, r)
        assert signature(t) == (ctx(l[1:]), ctx(r[1:]))
    else:
        assert isinstance(l[0].f, int) and ev.rule in ('copiesL', 'copiesR')
        assert t.swapped == (ev.rule == 'copiesR') and (t.l, t.r) == ((r, l) if t.swapped else (l, r))
        assert t.pending == t.l[0].ends
        check_batch(t)


def check_finish(t, ev, g):
    assert ev.rule == 'finish' and not ev.path
    if isinstance(t, Copies):
        assert not t.pending and t.partial == g
        return
    assert t.op == 'val'
    xs = t.data[0]+t.data[1]
    assert row(xs, True) == g.seq
    assert {u: (i, *s) for i, x in enumerate(xs) for u, s in x.sites} == g.site
    assert g.edges == {e for x in xs for e in x.edges}
    assert g.mate == {v: -v for v in g.site}

"""Executable marked port reduction, with explicit intermediate graphs.

The local interpreter consumes one choice at an incident link. No call to
compound_cut.eliminate, atomic_cut.cut or to a recognizer occurs here.
Wire i has signed ends i and -i. Slots and panels are immutable.
"""
from functools import lru_cache
from itertools import product
from typing import NamedTuple

if __package__:
    from .atomic_cut import Proof
    from .check_g8a import target
    from .compound_cut import dual
else:
    from atomic_cut import Proof
    from check_g8a import target
    from compound_cut import dual


def rank(f):
    return 1 if isinstance(f, int) else 1 + rank(f[1]) + rank(f[2])


def positions(n):
    return tuple(range(n))


def edge(u, v):
    return frozenset((u, v))


class Cell(NamedTuple):
    f: object
    sites: frozenset = frozenset()  # (signed end, relative path)
    edges: frozenset = frozenset()

    @property
    def ends(self):
        return frozenset(u for u, _ in self.sites)

    def restrict(self, keep):
        return Cell(self.f, frozenset((u, s) for u, s in self.sites if u in keep),
                    frozenset(e for e in self.edges if e <= keep))

    def child(self, i):
        points = frozenset((u, s[1:]) for u, s in self.sites if s[0] == i)
        keep = {u for u, _ in points}
        return Cell(self.f[i+1], points, frozenset(e for e in self.edges if e <= keep))

    def components(self):
        """Connected witnesses inside this slot, including isolated hits."""
        left = set(self.ends)
        while left:
            component = {min(left, key=lambda v: (abs(v), v))}
            while True:
                before = len(component)
                for e in self.edges:
                    if component & e:
                        component.update(e)
                if len(component) == before:
                    break
            yield frozenset(component)
            left -= component


def ctx(row):
    return tuple(x.f for x in row)


def blanks(row):
    return tuple(Cell(x.f) for x in row)


def ends(row):
    return frozenset(u for x in row for u, _ in x.sites)


def signed(row):
    points = ends(row)
    assert len(points) == sum(len(x.sites) for x in row)
    assert all(-u in points for u in points)


def slots(g, port):
    """Choose local signed coordinates, with the port first. Keep all gaps."""
    labels, _ = target(g.seq)
    ids = {}
    for u, s in g.site.items():
        if u not in ids:
            i = len(ids)//2 + 1
            ids[u] = i if labels[s] > 0 else -i
            ids[g.mate[u]] = -ids[u]
    order = (port,) + tuple(i for i in range(len(g.seq)) if i != port)
    result = tuple(Cell(
        g.seq[i], frozenset((ids[u], s[1:]) for u, s in g.site.items() if s[0] == i),
        frozenset(frozenset(ids[u] for u in e) for e in g.edges
                  if g.site[next(iter(e))][0] == i)) for i in order)
    return result, ids


def proof(row):
    signed(row)
    site = {u: (i, *s) for i, x in enumerate(row) for u, s in sorted(x.sites)}
    return Proof(ctx(row), site, {u: -u for u in site}, frozenset(e for x in row for e in x.edges))


def add(x, y):
    assert x.f == y.f and not x.ends & y.ends
    return Cell(x.f, x.sites | y.sites, x.edges | y.edges)


def close(op, x, y):
    assert not x.ends & y.ends
    edges = x.edges | y.edges
    if op == '&':
        assert x.sites and y.sites
        edges |= frozenset(edge(u, v) for u, v in product(x.ends, y.ends))
    else:
        assert op == '|'
    return Cell((op, x.f, y.f), frozenset(
        (u, (i, *s)) for i, slot in enumerate((x, y)) for u, s in slot.sites), edges)


def tag(row, bit):
    def fresh(u):
        return (2*(abs(u)-1) + bit + 1) * (1 if u > 0 else -1)
    return tuple(Cell(x.f, frozenset((fresh(u), s) for u, s in x.sites),
                      frozenset(frozenset(map(fresh, e)) for e in x.edges)) for x in row)


@lru_cache(maxsize=8192)
def demands(x):
    """Wire indices on both inputs of every individual join."""
    if not x.sites or isinstance(x.f, int):
        return ()
    if x.f[0] == '|':
        return demands(x.child(0)) + demands(x.child(1))
    needs = []
    for c in x.components():
        root = x.restrict(c)
        a, b = root.child(0), root.child(1)
        needs.append((frozenset(map(abs, a.ends)), frozenset(map(abs, b.ends))))
        needs.extend(demands(a) + demands(b))
    return tuple(needs)


def forced(bank, dead):
    req = set(map(abs, bank[0].ends))
    for y in bank[1:]:
        for a, b in demands(y):
            if a <= dead:
                req.update(b)
            if b <= dead:
                req.update(a)
    return req - dead


class Panel(NamedTuple):
    op: str
    data: tuple = ()
    children: tuple = ()


def val(l, d):
    return Panel('val', (l, d))


def cut_panel(n, l, r):
    return Panel('cut', (n, l, r))


def send(n, a, z, w):
    return Panel('send', (n, a, z, w))


def zip_panel(l, d, e):
    return Panel('zip', (l, d, e))


def under(op, p, *data):
    return Panel(op, data, (p,))


def marked(row):
    return tuple((x, i == 0) for i, x in enumerate(row))


def root(t, name, arg=None):
    """Perform one rewrite at the root. Contraction factors, split points
    and permutations are inputs, never an output proof or a traversal."""
    op, data, ch = t
    if op == 'cut':
        n, l, r = data
        assert n > 0 and dual(l[0].f) == r[0].f
        if name == 'eraseL':
            assert not l[0].sites
            return val(l[1:], blanks(r[1:]))
        if name == 'eraseR':
            assert not r[0].sites
            return val(blanks(l[1:]), r[1:])
        assert name in ('left', 'right') and l[0].sites and r[0].sites
        if name == 'right':
            l, r = r, l
        a = l[0].f
        assert isinstance(a, int) or a[0] == '&'
        sub = send(n-1, a, r, marked(l))
        return under('swap', sub) if name == 'right' else sub
    if op == 'send':
        n, a, z, w = data
        (x, m), tail = w[0], w[1:]
        def sub(v):
            return send(n, a, z, v)
        if name in ('ax', 'plugL', 'plugR'):
            assert len(w) == 2 and isinstance(x.f, int) and x.f > 0
            y, k = w[1]
            assert y.f == -x.f and len(x.sites) == len(y.sites) == 1
            signed((x, y))
            assert (m, k) == (name == 'plugL', name == 'plugR')
            if name == 'ax':
                return val((x, y), blanks(z[1:]))
            assert (x if m else y).f == a
            return val(z[:1], z[1:])
        if name == 'route':
            assert tuple(sorted(arg)) == positions(len(w))
            return under('route', sub(tuple(w[i] for i in arg)), w, arg)
        if name == 'pad':
            assert not m and not x.sites
            return under('pad', sub(tail), x.f)
        if name == 'par':
            assert not m and x.f[0] == '|'
            return under('par', sub(((x.child(0), False), (x.child(1), False))+tail))
        if name in ('add', 'split'):
            u, v = x.restrict(arg), x.restrict(x.ends-arg)
            assert m == (name == 'split') and add(u, v) == x
            p = sub(((u, m), (v, m))+tail)
            return p if m else under('sum', p)
        if name == 'mix':
            assert 0 < arg < len(w)
            u, v = w[:arg], w[arg:]
            out = Panel('mix', (), (sub(u), sub(v)))
        else:
            assert name in ('fire', 'tensor') and m == (name == 'fire')
            assert x.f[0] == '&' and 0 <= arg <= len(tail)
            b, c = x.child(0), x.child(1)
            assert close('&', b, c) == x and (not m or x.f == a)
            u = ((b, False),) + tail[:arg]
            v = ((c, False),) + tail[arg:]
            out = Panel(name, (n, z) if m else (), (sub(u), sub(v)))
        for bank in (u, v):
            signed(tuple(k for k, _ in bank))
        return out
    if op == 'joint':
        l, r = data
        x, y = l[0], r[0]
        if name == 'join':
            return val((close('&', x, y),), l[1:]+r[1:])
        assert name in ('brokenL', 'brokenR')
        side = name == 'brokenL'
        assert not (x if side else y).sites
        return under('dropL' if side else 'dropR',
                     Panel('loss', (r if side else l, frozenset())),
                     ('&', x.f, y.f), (l if side else r)[1:])
    if op == 'loss':
        bank, dead = data
        if name == 'delete':
            assert arg in forced(bank, dead)
            return Panel('loss', (bank, dead | {arg}))
        assert name == 'clear' and not forced(bank, dead)
        keep = {u for u in ends(bank) if abs(u) not in dead}
        return val(tuple(x.restrict(keep) for x in bank[1:]), ())
    if op == 'zip':
        l, a, b = data
        if name == 'nil':
            assert not a and not b
            return val(l, ())
        assert name == 'merge'
        return under('push', zip_panel(l, a[1:], b[1:]), add(a[0], b[0]))
    assert ch and all(c.op == 'val' for c in ch)
    l, d = ch[0].data
    if len(ch) == 2:
        m, e = ch[1].data
        if op == 'mix':
            assert name == 'combine'
            return zip_panel(tag(l, 0)+tag(m, 1), tag(d, 0), tag(e, 1))
        if op == 'tensor':
            assert name == 'rebuild'
            return under('weave', Panel('joint', (tag(l+d, 0), tag(m+e, 1))),
                         ctx(l[1:]), ctx(d), ctx(m[1:]), ctx(e))
        assert op == 'fire' and name in ('firstL', 'firstR')
        n, z = data
        rev = name == 'firstR'
        if rev:
            l, d, m, e = m, e, l, d
        u, v = z[0].child(int(rev)), z[0].child(int(not rev))
        return under('wait', cut_panel(n, l+d, (u, v)+z[1:]),
                     rev, n, ctx(l[1:]), ctx(d), ctx(m[1:]), ctx(e), m+e)
    if op == 'swap':
        assert name == 'swap'
        return val(d, l)
    if op == 'route':
        assert name == 'returnRoute'
        w, order = data
        tickets = {i: y for i, y in zip((i for i in order if not w[i][1]), l, strict=True)}
        return val(tuple(tickets[i] for i in sorted(tickets)), d)
    if op == 'pad':
        assert name == 'returnPad'
        return val((Cell(data[0]),)+l, d)
    if op in ('sum', 'par'):
        assert name == ('returnAdd' if op == 'sum' else 'returnPar')
        s = add(l[0], l[1]) if op == 'sum' else close('|', l[0], l[1])
        return val((s,)+l[2:], d)
    if op == 'push':
        assert name == 'push'
        return val(l, data+d)
    if op == 'again':
        assert name == 'again'
        return zip_panel(l, d, data[0])
    if op in ('dropL', 'dropR'):
        f, tail = data
        assert name == op and not d
        return val((Cell(f),), tail+l if op == 'dropL' else l+tail)
    if op == 'weave':
        assert name == 'weave'
        i, j, k, _ = map(len, data)
        return zip_panel(l+d[:i]+d[i+j:i+j+k], d[i:i+j], d[i+j+k:])
    if op == 'wait':
        assert name == 'second'
        rev, n, a, b, c, g, y = data
        return under('seal', cut_panel(n, y, d[:1]+l+d[1:]), rev, a, b, c, g)
    assert op == name == 'seal'
    rev, left, delta, right, _ = data
    i, j, k = map(len, (left, delta, right))
    p, a, c = d[:i], d[i:i+j], d[i+j:]
    q, b = l[:k], l[k:]
    return under('again', zip_panel(q+p, b, a) if rev else zip_panel(p+q, a, b), c)


class Copies(NamedTuple):
    """L = receiver and R = copied template, both with selected root first."""
    l: tuple
    r: tuple
    swapped: bool
    pending: frozenset
    partial: Proof


def allocate(l, r, swapped, remaining, previous=None):
    """Extend the partial drawing. Key (0,u) retains an L vertex.
    Key (i,u) denotes u in the new R bank indexed by hit i."""
    left, right = proof(l), proof(r)
    sites = {}
    mate = {}
    edges = set()
    if previous is None:
        new = {(0, u) for u in left.site if u not in l[0].ends and -u not in l[0].ends}
        assert remaining == l[0].ends
    else:
        assert remaining < previous.pending
        i, = previous.pending - remaining
        new = {(i, u) for u in right.site}
        sites.update(previous.partial.site)
        mate.update(previous.partial.mate)
        edges.update(previous.partial.edges)
    assert not new.intersection(sites)
    seq = ctx(r[1:]+l[1:] if swapped else l[1:]+r[1:])

    def project(v):
        i, u = v
        if not i:
            return 0, u
        return (0, -i) if u in r[0].ends else (i, u)

    for v in sorted(new):
        b, w = project(v)
        z, *path = (right if b else left).site[w]
        assert z != 0
        offset = len(r)-1 if swapped and not b else len(l)-1 if b and not swapped else 0
        sites[v] = (z-1+offset, *path)
        mate[v] = (v[0], -v[1])
    for u in new:
        i, a = project(u)
        for v in sites:
            j, b = project(v)
            if i == j and edge(a, b) in (right if i else left).edges:
                edges.add(edge(u, v))
    return Copies(l, r, swapped, remaining, Proof(seq, sites, mate, frozenset(edges)))


def opening(l, r, rule):
    assert l[0].f == dual(r[0].f)
    if not isinstance(l[0].f, int):
        assert rule == 'chart'
        return cut_panel(rank(l[0].f), l, r)
    assert rule in ('copiesL', 'copiesR')
    if rule == 'copiesR':
        l, r = r, l
    assert not l[0].sites or r[0].sites
    return allocate(l, r, rule == 'copiesR', l[0].ends)


def readout(t):
    if isinstance(t, Copies):
        assert not t.pending
        return t.partial
    assert t.op == 'val'
    return proof(t.data[0] + t.data[1])


class Redex(NamedTuple):
    path: tuple
    rule: str
    arg: object = None


def walk(t, path):
    for k in path:
        assert 0 <= k < len(t.children)
        t = t.children[k]
    return t


def replace(t, path, u):
    if not path:
        return u
    k, ch = path[0], t.children
    return t._replace(children=ch[:k] + (replace(ch[k], path[1:], u),) + ch[k+1:])


def advance(t, event):
    path, rule, arg = event
    if isinstance(t, Copies):
        assert not path and rule == 'copy' and arg in t.pending
        return allocate(t.l, t.r, t.swapped, t.pending - {arg}, t)
    return replace(t, path, root(walk(t, path), rule, arg))


def tensor_split(w, i):
    """Determine an actual mate-closed cut in the incident drawing."""
    x, _ = w[i]
    other = [j for j in range(len(w)) if j != i]
    left, right = x.child(0).ends, x.child(1).ends
    side = set()
    while True:
        before = len(side)
        for j in other:
            if j in side:
                continue
            bank = w[j][0].ends
            if any(-v in left for v in bank):
                side.add(j)
                left |= bank
        if len(side) == before:
            break
    if any(-v in right for v in left):
        return None
    order = (i,) + tuple(j for j in other if j in side) + tuple(j for j in other if j not in side)
    return order, len(side)


def select_send(w, context_first=False):
    """Choose an incident factor only. A route can expose a non-head slot."""
    plain = positions(len(w))

    def expose(order, label, arg=None):
        return ('route', order) if order != plain else (label, arg)

    for i, (x, m) in enumerate(w):
        first = (i,) + plain[:i] + plain[i+1:]
        if not x.sites:
            assert not m
            return expose(first, 'pad')
        if not isinstance(x.f, int) and x.f[0] == '|':
            assert not m
            return expose(first, 'par')
        parts = tuple(x.components())
        if len(parts) > 1:
            return expose(first, 'split' if m else 'add', parts[0])
    indices = sorted(plain, key=lambda i: context_first and w[i][1])
    for i in indices:
        x, m = w[i]
        if not isinstance(x.f, int):
            result = tensor_split(w, i)
            if result:
                order, k = result
                return expose(order, 'fire' if m else 'tensor', k)
    # Only literal pairs remain. Peel one whole axiom at a time.
    assert all(isinstance(x.f, int) for x, _ in w)
    u, = w[0][0].ends
    j, = (j for j, (x, _) in enumerate(w) if -u in x.ends)
    if len(w) > 2:
        return expose((0, j) + tuple(i for i in plain if i not in (0, j)), 'mix', 2)
    return expose((0, 1) if u > 0 else (1, 0),
                  'plugL' if w[0][1] else 'plugR' if w[1][1] else 'ax')


def direction(l, r, copy):
    if not l[0].sites or not r[0].sites:
        return 'eraseL' if not l[0].sites and (copy or r[0].sites) else 'eraseR'
    f = l[0].f
    return 'left' if (copy if isinstance(f, int) else f[0] == '&') else 'right'


def choose(t, copy, reverse, policy='left', rng=None):
    """One scheduling decision on the present state, independent of G8b."""
    if isinstance(t, Copies):
        if not t.pending:
            return None
        hits = sorted(t.pending)
        return Redex((), 'copy', rng.choice(hits) if policy == 'random' else hits[0])
    if t.op == 'val':
        return None
    path = ()
    while True:
        ready = [i for i, v in enumerate(t.children) if v.op != 'val']
        if not ready:
            break
        i = rng.choice(ready) if policy == 'random' else ready[-1 if policy == 'right' else 0]
        t = t.children[i]
        path += (i,)
    op, data, ch = t
    arg = None
    if op == 'cut':
        name = direction(data[1], data[2], copy)
    elif op == 'send':
        name, arg = select_send(data[-1], policy == 'context')
    elif op == 'joint':
        name = 'brokenL' if not data[0][0].sites else 'brokenR' if not data[1][0].sites else 'join'
    elif op == 'zip':
        name = 'merge' if data[1] else 'nil'
    elif op == 'loss':
        candidates = sorted(forced(*data))
        name = 'delete' if candidates else 'clear'
        if candidates:
            arg = rng.choice(candidates) if policy == 'random' else candidates[0]
    elif op == 'fire':
        name = 'firstR' if reverse else 'firstL'
    else:
        name = {'mix': 'combine', 'tensor': 'rebuild', 'wait': 'second',
                'par': 'returnPar', 'sum': 'returnAdd', 'route': 'returnRoute',
                'pad': 'returnPad'}.get(op, op)
    return Redex(path, name, arg)


def run(l, r, copy, reverse, policy='left', rng=None, limit=4096):
    """Generate the redex stream and its states. The replay checker
    verifies each edge separately, without using the scheduler."""
    rule = 'chart'
    if isinstance(l[0].f, int):
        rule = 'copiesL' if direction(l, r, copy) in ('eraseL', 'left') else 'copiesR'
    t = opening(l, r, rule)
    yield Redex((), rule), t
    for step in range(limit+1):
        event = choose(t, copy, reverse, policy, rng)
        if event is None:
            yield Redex((), 'finish'), readout(t)
            return
        if step == limit:
            break
        t = advance(t, event)
        yield event, t
    raise AssertionError('replay limit exceeded')

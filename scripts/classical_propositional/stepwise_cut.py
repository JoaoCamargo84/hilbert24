"""One phase in list syntax, move by move, and its relation with a panel.

A code is an ordinary list proof with explicit exchange. A state is the
tree of frames that the strategy has opened. match and cast compare a
state with the present marked graph. They read the present data only.
They never run either side and never ask for a result.
"""
from functools import lru_cache
from typing import NamedTuple

if __package__:
    from .compound_cut import dual
    from .elementary_check import row, survivor
    from .elementary_cut import Cell, add, close, ctx, ends, rank, tag
else:
    from compound_cut import dual
    from elementary_check import row, survivor
    from elementary_cut import Cell, add, close, ctx, ends, rank, tag


# Codes: ax a | ex order p | wk f p | par p | ctr p | tensor n p q
# | mix n p q | cut f p q owner. An order may name just a prefix.

def act(order, xs):
    return tuple(xs[i] for i in order) + tuple(xs[len(order):])


def inverse(order):
    out = [0] * len(order)
    for i, j in enumerate(order):
        out[j] = i
    return tuple(out)


@lru_cache(maxsize=8192)
def judge(p, cuts=False):
    """The exact ordered conclusion."""
    op = p[0]
    if op == 'ax':
        assert p[1] > 0
        return p[1], -p[1]
    if op in ('tensor', 'mix', 'cut'):
        l, m = judge(p[2], cuts), judge(p[3], cuts)
        if op == 'cut':
            assert cuts and l[0] == p[1] and m[0] == dual(l[0])
            return l[1:] + m[1:]
        if op == 'mix':
            assert len(l) == p[1]
            return l + m
        assert len(l) == p[1] + 1
        return (('&', l[0], m[0]),) + l[1:] + m[1:]
    l = judge(p[-1], cuts)
    if op == 'ex':
        assert sorted(p[1]) == list(range(len(p[1]))) and len(p[1]) <= len(l)
        return act(p[1], l)
    if op == 'wk':
        return (p[1],) + l
    if op == 'par':
        return (('|', l[0], l[1]),) + l[2:]
    assert op == 'ctr' and l[0] == l[1]
    return l[1:]


def spin(l, r):
    """Join two heads. A blank head removes what the other one supports."""
    x, y = l[0], r[0]
    if x.sites and y.sites:
        return close('&', x, y), l[1:] + r[1:]
    head = Cell(('&', x.f, y.f))
    return head, (l[1:] + prune(r) if not x.sites else prune(l) + r[1:])


def prune(bank):
    live = survivor(bank)
    return tuple(x.restrict({u for u in x.ends if abs(u) in live}) for x in bank[1:])


@lru_cache(maxsize=8192)
def value(p):
    """The drawing of a cut-free code, by recursion on its inferences."""
    op = p[0]
    if op == 'ax':
        return Cell(p[1], frozenset([(1, ())])), Cell(-p[1], frozenset([(-1, ())]))
    if op in ('tensor', 'mix'):
        l, m = tag(value(p[2]), 0), tag(value(p[3]), 1)
        if op == 'mix':
            return l + m
        head, side = spin(l, m)
        return (head,) + side
    xs = value(p[-1])
    if op == 'ex':
        return act(p[1], xs)
    if op == 'wk':
        return (Cell(p[1]),) + xs
    if op == 'par':
        return (close('|', xs[0], xs[1]),) + xs[2:]
    assert op == 'ctr'
    return (add(xs[0], xs[1]),) + xs[2:]


@lru_cache(maxsize=8192)
def bits(p):
    """Activity of the conclusion if no tensor has a blank premise."""
    op = p[0]
    if op == 'ax':
        return True, True
    if op in ('tensor', 'mix'):
        l, m = bits(p[2]), bits(p[3])
        if l is None or m is None or op == 'tensor' and not (l[0] and m[0]):
            return None
        return l + m if op == 'mix' else (True,) + l[1:] + m[1:]
    b = bits(p[-1])
    if b is None:
        return None
    if op == 'ex':
        return act(p[1], b)
    return (False,) + b if op == 'wk' else (b[0] or b[1],) + b[2:]


def names(xs, ys):
    """A bijection of wires that keeps every occurrence and every edge."""
    if ctx(xs) != ctx(ys):
        return None

    def scan(bank):
        at = {u: (i, *s) for i, x in enumerate(bank) for u, s in x.sites}
        links = {e for x in bank for e in x.edges}
        wires = sorted({abs(u) for u in at})
        kind = {i: tuple((at.get(u), sum(u in e for e in links)) for u in (i, -i)) for i in wires}
        return at, links, kind

    (a, r, k), (b, s, t) = scan(xs), scan(ys)
    if len(a) != len(b) or len(r) != len(s):
        return None
    options = {i: [j for j in t if t[j] == k[i]] for i in k}
    order = sorted(options, key=lambda i: len(options[i]))

    def image(u, m):
        return m[abs(u)] * (1 if u > 0 else -1)

    def visit(m):
        if len(m) == len(order):
            return m
        i = order[len(m)]
        for j in options[i]:
            if j in m.values():
                continue
            new = m | {i: j}
            if all((frozenset((u, v)) in r) == (frozenset((image(u, new), image(v, new))) in s)
                   for u in (i, -i) for w in new for v in (w, -w)):
                found = visit(new)
                if found is not None:
                    return found
        return None
    return visit({})


def rename(xs, m):
    def go(u):
        return m[abs(u)] * (1 if u > 0 else -1)
    return tuple(Cell(x.f, frozenset((go(u), s) for u, s in x.sites),
                      frozenset(frozenset(map(go, e)) for e in x.edges)) for x in xs)


@lru_cache(maxsize=8192)
def rep(p, xs):
    """The code prints this row, up to the names of its wires."""
    assert judge(p) == row(xs, True) and ends(xs)
    m = names(value(p), xs)
    assert m is not None, 'the code prints another drawing'
    return m


def unfold(p, xs):
    """The rows of the premises in the names of the conclusion."""
    assert bits(p) is not None
    m = rep(p, xs)
    if p[0] in ('tensor', 'mix'):
        return [rename(tag(value(q), i), m) for i, q in enumerate(p[2:4])]
    return [rename(value(p[-1]), m)]


# Derived rules, with the bracketing of the Lean definitions.

def roll(n, m, p):
    return 'ex', tuple(range(n, n+m)) + tuple(range(n)), p


def pad(d, p):
    for f in reversed(d):
        p = ('wk', f, p)
    return p


def fill(n, d, p):
    return roll(len(d), n, pad(d, p))


def pivot(n, p):
    return roll(n, 1, p)


def gather(d, p):
    if not d:
        return p
    n = d - 1
    r = ('ctr', ('ex', (0, n+1) + tuple(range(1, n+1)), p))
    return pivot(n, gather(n, roll(1, 2*n, r)))


def collect(n, d, p):
    return roll(d, n, gather(d, roll(n, 2*d, p)))


def combine(n, m, d, p):
    order = tuple(range(n)) + tuple(range(n+d, n+d+m)) + tuple(range(n, n+d))
    return collect(n+m, d, ('ex', order, p))


def triple(n, m, d, p):
    return collect(n+m, d, combine(n, m, d, p))


def seam(r, k, h, d, p):
    k, h, d = map(len, (k, h, d))
    return triple(h, k, d, p) if r else triple(k, h, d, roll(h+d, k+d, p))


# Masks. A bit says that the socket may be hit.

def source(w):
    return tuple(f for f, _ in w)


def rest(w):
    return tuple(f for f, m in w if not m)


def busy(w):
    return any(m for _, m in w)


def pattern(w):
    return tuple((x.f, m) for x, m in w)


def stay(w):
    return tuple(x for x, m in w if not m)


def look(xs):
    return tuple((x.f, bool(x.sites)) for x in xs)


def port(f, d):
    return ((f, True),) + tuple((g, False) for g in d)


def within(xs, mask):
    assert ctx(xs) == source(mask)
    assert all(b or not x.sites for x, (_, b) in zip(xs, mask)), 'a hit is at another socket'


def face(f):
    return isinstance(f, int) or f[0] == '&'


class State(NamedTuple):
    op: str
    data: tuple = ()
    children: tuple = ()


def done(p):
    return State('done', (p,))


def stack(f, d, q, w, e, p, at, k=0):
    if not w:
        return fill(len(e), d, p)
    (g, m), t = w[0], w[1:]
    if not m:
        return pivot(len(rest(t)), stack(f, d, q, t, (g,)+e, roll(1, len(t), p), at, k+1))
    p = ('cut', f, p, q, (at, k))
    if not busy(t):
        return p
    return collect(len(rest(t)+e), len(d), stack(f, d, q, t, e+d, p, at, k+1))


def erase(c, at=()):
    """The present expression. Each cut node carries its owner, which is a
    frame and, in a packet, the position of the marked socket."""
    op, d, ch = c
    if op == 'done':
        return d[0]
    if op == 'cut':
        return 'cut', d[0], d[3], d[4], (at, None)
    if op == 'send':
        f, delta, q, w, p = d
        return stack(f, delta, q, w, (), p, at)
    subs = [erase(x, at+(i,)) for i, x in enumerate(ch)]
    p = subs[0]
    if op == 'ex':
        order, w = d
        # The word acts on the residual sockets of the packet.
        kept = [i for i, (_, m) in enumerate(w) if not m]
        full = tuple(order) + tuple(range(len(order), len(w)))
        return 'ex', tuple(kept.index(i) for i in full if not w[i][1]), p
    if op == 'wk':
        return 'wk', d[0], p
    if op in ('par', 'ctr'):
        return op, p
    if op == 'mix':
        n, m, k = d
        return combine(n, m, k, ('mix', n+k, *subs))
    if op == 'tensor':
        n, m, k = d
        return combine(n+1, m, k, ('tensor', n+k, *subs))
    if op == 'fire':
        f, l, m, delta, q = d
        k = len(delta)
        p = ('cut', f, ('tensor', len(l)+k, *subs), q, (at, None))
        return triple(len(l), len(m), k, p)
    if op == 'turn':
        return roll(*d, p)
    if op == 'wait':
        r, b, k, h, delta, q = d
        return seam(r, k, h, delta, ('cut', b, q, pivot(len(k+delta), p), (at, None)))
    assert op == 'seal'
    return seam(*d, p)


def premises(p):
    """The direct subterms with their positions."""
    if p[0] == 'ax':
        return ()
    if p[0] in ('tensor', 'mix', 'cut'):
        return (2, p[2]), (3, p[3])
    return (len(p)-1, p[-1]),


def operands(c):
    """The stored codes of a state. rep has judged them without cuts."""
    d = c.data
    yield from {'done': d, 'cut': d[3:], 'send': (d[2:3]+d[4:]), 'fire': d[4:], 'wait': d[5:]}.get(
        c.op, ())
    for x in c.children:
        yield from operands(x)


def cuts(p, skip=frozenset()):
    """The binary cuts of an expression with their addresses. Stored
    codes are skipped by identity."""
    todo = [((), p)]
    while todo:
        at, p = todo.pop()
        if id(p) not in skip:
            if p[0] == 'cut':
                yield at, p
            todo.extend((at+(i,), q) for i, q in premises(p))


def vital(c):
    """Every marked socket of every present packet is hit."""
    if c.op == 'send':
        return all(x.sites or not m for x, (_, m) in zip(value(c.data[4]), c.data[3], strict=True))
    return all(map(vital, c.children))


def lively(a):
    """Every present packet of a panel has a hit."""
    if a.op == 'send':
        return any(x.sites for x, _ in a.data[3])
    return all(map(lively, a.children))


def busy_name(rule, w):
    return 'cross', rule, busy(w)


def clean_head(p):
    b = bits(p)
    return b is not None and b[0]


def cross(c):
    """Move a packet across the last inference of its receiver."""
    f, d, q, w, p = c.data
    assert bits(p) is not None, 'the receiver is not clean'
    op = p[0]
    def sub(v, r):
        return State('send', (f, d, q, v, r))
    if op == 'ax':
        marks = tuple(m for _, m in w)
        assert marks != (True, True)
        if not busy(w):
            return ('cross', 'ax', False), done(fill(2, d, p))
        return ('plug',), done(q)
    if op == 'ex':
        order, r = p[1:]
        inner = act(inverse(order), w)
        return busy_name('ex', w), State('ex', (order, inner), (sub(inner, r),))
    (g, m), t = (w[0], w[1:])
    if op == 'wk':
        assert not m, 'a marked blank has no rule'
        return busy_name('wk', w), State('wk', (g,), (sub(t, p[2]),))
    if op == 'par':
        assert not m
        return busy_name('par', w), State('par', (), (sub(((g[1], False), (g[2], False))+t, p[1]),))
    if op == 'ctr':
        r = sub(((g, m), (g, m))+t, p[1])
        return (('split',), r) if m else (busy_name('ctr', w), State('ctr', (), (r,)))
    n, r, s = p[1:]
    if op == 'mix':
        u, v = w[:n], w[n:]
        return busy_name('mix', w), State('mix', (len(rest(u)), len(rest(v)), len(d)),
                                          (sub(u, r), sub(v, s)))
    u, v = t[:n], t[n:]
    pair = sub(((g[1], False),)+u, r), sub(((g[2], False),)+v, s)
    if m:
        assert g == f
        return ('meet',), State('fire', (f, rest(u), rest(v), d, q), pair)
    return busy_name('tensor', w), State('tensor', (len(rest(u)), len(rest(v)), len(d)), pair)


CODES = {'cut': (3, 4), 'send': (4,), 'fire': (4,)}


def go(c, rule, arg=None):
    """One move of the strategy at the root of a state, with its name."""
    op, d, ch = c
    if rule == 'expose':
        k, p = arg
        assert k in CODES[op] and judge(p) == judge(d[k])
        assert names(value(d[k]), value(p)) is not None
        return ('silent',), c._replace(data=d[:k]+(p,)+d[k+1:])
    if op == 'cut':
        f, l, m, p, q = d
        if rule in ('dropL', 'dropR'):
            r = p if rule == 'dropL' else q
            assert r[0] == 'wk' and bits(r[2]) is not None
            return ('drop',), done(fill(len(l), m, r[2]) if rule == 'dropL' else pad(l, r[2]))
        assert clean_head(p) and clean_head(q)
        if rule == 'left':
            assert face(f)
            return ('take', True), State('send', (f, m, q, port(f, l), p))
        g = dual(f)
        assert rule == 'right' and face(g)
        return ('take', False), State('turn', (len(m), len(l)), (
            State('send', (g, l, p, port(g, m), q)),))
    if op == 'send':
        assert rule == 'cross'
        return cross(c)
    assert all(x.op == 'done' for x in ch), 'the frame is still open'
    rs = [x.data[0] for x in ch]
    if op == 'fire':
        f, l, m, delta, q = d
        assert q[0] == 'par' and bits(q) is not None
        x, y, s = f[1], f[2], q[1]
        a, b = rs
        if rule == 'first':
            t = State('cut', (x, l+delta, (dual(y),)+delta, a, s))
            return ('main', False), State('wait', (False, y, l, m, delta, b), (t,))
        assert rule == 'second'
        t = State('cut', (y, m+delta, (dual(x),)+delta, b, ('ex', (1, 0), s)))
        return ('main', True), State('wait', (True, x, m, l, delta, a), (t,))
    if op == 'wait':
        assert rule == 'resume'
        r, b, k, h, delta, q = d
        t = State('cut', (b, h+delta, k+delta+delta, q, pivot(len(k+delta), rs[0])))
        return ('resume',), State('seal', (r, k, h, delta), (t,))
    assert rule == 'close'
    return ('close', 'pair' if op == 'seal' else op), done(erase(c))


# The relation for a compound edge.

def settled(a):
    """The value of a panel with bookkeeping only, by equations on the row."""
    op, d, ch = a
    if op == 'val':
        return d
    if op == 'zip':
        l, x, y = d
        assert ctx(x) == ctx(y)
        return l, tuple(map(add, x, y))
    if op == 'joint':
        head, side = spin(*d)
        return (head,), side
    if op == 'loss':
        bank, dead = d
        assert not dead & survivor(bank), 'a surviving wire was deleted'
        return prune(bank), ()
    assert op in ('push', 'again', 'dropL', 'dropR', 'weave'), 'a cut is still open'
    l, k = settled(ch[0])
    if op == 'push':
        return l, d + k
    if op == 'again':
        assert ctx(k) == ctx(d[0])
        return l, tuple(map(add, k, d[0]))
    if op == 'weave':
        assert len(l) == 1
        i, j, n, m = map(len, d)
        assert ctx(k) == d[0]+d[1]+d[2]+d[3] and j == m
        return l + k[:i] + k[i+j:i+j+n], tuple(map(add, k[i:i+j], k[i+j+n:]))
    f, tail = d
    assert not k
    return (Cell(f),), (tail + l if op == 'dropL' else l + tail)


def match(c, a, u, v, at=(), log=None):
    """Check one present state against one present panel. u and v are the
    interface masks. The log lists the clause at each frame, and at each
    cut the marked socket, the template and the colour bijection."""
    log = [] if log is None else log
    op, d, ch = c
    log.append((at, op, a.op))
    if op == 'done':
        p, k = settled(a)
        rep(d[0], p+k)
        within(p, u)
        within(k, v)
        return log
    if op == 'cut':
        f, l, m, p, q = d
        assert a.op == 'cut'
        n, x, y = a.data
        assert x[0].f == f and y[0].f == dual(f) and rank(f) <= n
        assert (l, m) == (source(u), source(v))
        rep(p, x)
        log.append(((at, None), q, rep(q, y)))
        within(x[1:], u)
        within(y[1:], v)
        return log
    if op == 'send':
        f, delta, q, w, p = d
        assert a.op == 'send'
        n, g, z, alpha = a.data
        assert g == f and face(f) and rank(f) <= n+1 and z[0].f == dual(f)
        assert pattern(alpha) == w, 'a mark is at another socket'
        assert all(h == f for h, m in w if m)
        assert delta == source(v)
        rep(p, tuple(x for x, _ in alpha))
        m = rep(q, z)
        log.extend(((at, i), q, m) for i, (_, k) in enumerate(alpha) if k)
        within(stay(alpha), u)
        within(z[1:], v)
        return log

    def sub(i, x, y):
        match(ch[i], a.children[i], x, y, at+(i,), log)

    if op == 'ex':
        order, w = d
        assert a.op == 'route'
        beta, back = a.data
        alpha = tuple(beta[i] for i in back)
        assert pattern(alpha) == w
        assert act(order, alpha) == beta, 'a ticket was moved'
        row(tuple(x for x, _ in alpha), True)
        within(stay(beta), u)
        sub(0, look(stay(alpha)), v)
    elif op == 'wk':
        assert a.op == 'pad' and a.data == d and u[0][0] == d[0]
        sub(0, u[1:], v)
    elif op in ('par', 'ctr'):
        assert a.op == ('par' if op == 'par' else 'sum')
        (f, b), t = u[0], u[1:]
        assert op == 'ctr' or f[0] == '|'
        x, y = (f[1], f[2]) if op == 'par' else (f, f)
        sub(0, ((x, b), (y, b))+t, v)
    elif op in ('mix', 'tensor'):
        n, m, k = d
        assert a.op == op and k == len(v)
        head = u[:1] if op == 'tensor' else ()
        t = u[len(head):]
        assert len(t) == n+m
        if head:
            (f, b), = head
            assert b and f[0] == '&'
        for i, (part, n) in enumerate(((t[:n], n), (t[n:], m))):
            sub(i, (((f[i+1], True),) if head else ())+part, v)
    elif op == 'fire':
        f, l, m, delta, q = d
        assert a.op == 'fire'
        n, z = a.data
        s, t = u[:len(l)], u[len(l):]
        assert (source(s), source(t), source(v)) == (l, m, delta) and f[0] == '&'
        assert z[0].f == dual(f) and rank(f) <= n+1
        log.append(((at, None), q, rep(q, z)))
        within(z[1:], v)
        sub(0, ((f[1], True),)+s, v)
        sub(1, ((f[2], True),)+t, v)
    elif op == 'turn':
        assert a.op == 'swap' and d == (len(v), len(u))
        sub(0, v, u)
    elif op == 'wait':
        r, b, k, h, delta, q = d
        assert a.op == 'wait' and a.data[2:6] == (k, delta, h, delta) and a.data[0] == r
        n, y = a.data[1], a.data[6]
        s, t = (u[len(h):], u[:len(h)]) if r else (u[:len(k)], u[len(k):])
        assert (source(s), source(t), source(v)) == (k, h, delta)
        assert y[0].f == b and rank(b) <= n
        # The template of this cut is the returned part below. Its operand
        # on the left is stored.
        log.append(((at, None), q, rep(q, y)))
        within(y[1:], t+v)
        sub(0, s+v, ((dual(b), True),)+v)
    else:
        assert op == 'seal'
        r, k, h, delta = d
        assert a.op == 'seal' and a.data == (r, k, delta, h, delta)
        s, t = (u[len(h):], u[:len(h)]) if r else (u[:len(k)], u[len(k):])
        assert (source(s), source(t), source(v)) == (k, h, delta)
        sub(0, t+v, s+v+v)
    return log


def claims(c, e, log):
    """Every cut of the present expression has exactly one owner in the
    log, and the template in the log is one of its two premises."""
    here = list(cuts(e, frozenset(map(id, operands(c)))))
    found = {p[4]: (at, p) for at, p in here}
    owners = [x for x in log if x[1] and not isinstance(x[1], str)]
    assert len(found) == len(owners) == len(here)
    out = []
    for owner, q, m in owners:
        at, p = found.pop(owner)
        # A waiting pair stores its left operand.
        assert q in (p[2], p[3])
        out.append((owner, at, p[1], m))
    return out


# The relation for a literal edge. A witness has the names of the wires
# at each open packet and at each returned part.

class Trail(NamedTuple):
    op: str
    data: tuple = ()
    children: tuple = ()


def number(rows):
    """Give integer wires to cells whose ends are pairs (i, u)."""
    ids = {}
    def wire(v):
        i, u = v
        n = ids.setdefault((i, abs(u)), len(ids)+1)
        return n if u > 0 else -n
    return tuple(Cell(f, frozenset((wire(v), s) for v, s in sites),
                      frozenset(frozenset(map(wire, e)) for e in links))
                 for f, sites, links in rows)


def expand(box, kept, hits):
    """The kept sockets and the copies of the opposite context for the
    given hits, by inverse fibres of the projection."""
    l, r = box.l, box.r
    tips = r[0].ends
    port_ends = l[0].ends

    def clones(v):
        return [(-v, u) for u in tips] if -v in port_ends else [(0, v)]

    def dyed(x):
        return (x.f, {(w, s) for v, s in x.sites for w in clones(v)},
                {frozenset((s, t)) for e in x.edges for a, b in [tuple(e)]
                 for s in clones(a) for t in clones(b)})

    def copies(y):
        return (y.f, {((i, v), s) for i in hits for v, s in y.sites},
                {frozenset((i, v) for v in e) for i in hits for e in y.edges})
    return [dyed(x) for x in kept], [copies(y) for y in r[1:]]


def trail(c, t, box, log, at=()):
    """Return the kept sockets, the hits of this part, and those whose
    copy is still pending."""
    op, d, ch = c
    log.append((at, op, 'copies'))
    assert t.op == op
    if op == 'done':
        kept, hits = t.data
        rep(d[0], number([x for bank in expand(box, kept, hits) for x in bank]))
        return kept, hits, frozenset()
    if op == 'send':
        f, delta, q, w, p = d
        alpha = t.data
        assert f == box.l[0].f and delta == ctx(box.r[1:])
        assert pattern(alpha) == w, 'a mark is at another socket'
        assert all(x.f == f and x.sites for x, m in alpha if m)
        rep(p, tuple(x for x, _ in alpha))
        m = rep(q, box.r)
        log.extend(((at, i), q, m) for i, (_, k) in enumerate(alpha) if k)
        hits = frozenset(u for x, k in alpha if k for u in x.ends)
        return stay(alpha), hits, hits
    subs = [trail(x, y, box, log, at+(i,)) for i, (x, y) in enumerate(
        zip(ch, t.children, strict=True))]
    kept, hits, left = subs[0]
    if op == 'ex':
        order, w = d
        alpha = t.data
        assert pattern(alpha) == w and stay(alpha) == kept
        return stay(act(order, alpha)), hits, left
    if op == 'wk':
        return (Cell(d[0]),)+kept, hits, left
    if op == 'par':
        return (close('|', kept[0], kept[1]),)+kept[2:], hits, left
    if op == 'ctr':
        return (add(kept[0], kept[1]),)+kept[2:], hits, left
    assert op in ('mix', 'tensor')
    more, also, later = subs[1]
    k = int(op == 'tensor')
    assert d == (len(kept)-k, len(more)-k, len(box.r)-1)
    assert not hits & also and not ends(kept) & ends(more)
    head = (close('&', kept[0], more[0]),) if k else ()
    return head+kept[k:]+more[k:], hits | also, left | later


def cast(c, t, box, log=None):
    """Compare a literal phase with its box and its pending copies."""
    log = [] if log is None else log
    if box.swapped and c.op != 'done':
        assert c.op == 'turn' and c.data == (len(box.l)-1, len(box.r)-1)
        log.append(((), 'turn', 'copies'))
        kept, hits, left = trail(c.children[0], t, box, log, (0,))
    elif c.op == 'done':
        assert t.op == 'done' and not box.pending
        kept, hits, left = *t.data, frozenset()
        parts = expand(box, kept, hits)
        rep(c.data[0], number([x for bank in (parts[::-1] if box.swapped else parts)
                               for x in bank]))
        log.append(((), 'done', 'copies'))
    else:
        kept, hits, left = trail(c, t, box, log)
    assert kept == box.l[1:] and hits == box.l[0].ends, 'other sockets are kept'
    assert left == box.pending, 'another copy is pending'
    return log


def follow(c, t):
    """The witness after a packet crosses the last rule of its receiver.
    Return it with the hit whose copy is made, if any."""
    alpha = t.data
    p, w = c.data[4], c.data[3]
    xs = tuple(x for x, _ in alpha)
    name, new = cross(c)
    if new.op == 'done':
        hits = frozenset(u for x, m in alpha if m for u in x.ends)
        return Trail('done', (stay(alpha), hits)), hits or None
    rows = unfold(p, xs)
    if new.op == 'send':
        return Trail('send', tuple(zip(rows[0], (m for _, m in new.data[3])))), None
    kids = tuple(Trail('send', tuple(zip(r, (m for _, m in s.data[3]))))
                 for r, s in zip(rows, new.children, strict=True))
    return Trail(new.op, kids[0].data if new.op == 'ex' else (), kids), None


def folded(c, t):
    """The witness after a frame whose parts have returned is closed."""
    parts = [x.data for x in t.children]
    kept, hits = parts[0]
    if c.op == 'ex':
        kept = stay(act(c.data[0], t.data))
    elif c.op == 'wk':
        kept = (Cell(c.data[0]),)+kept
    elif c.op in ('par', 'ctr'):
        x, y = kept[:2]
        kept = (close('|', x, y) if c.op == 'par' else add(x, y),)+kept[2:]
    else:
        more, also = parts[1]
        k = int(c.op == 'tensor')
        kept = ((close('&', kept[0], more[0]),) if k else ())+kept[k:]+more[k:]
        hits |= also
    return Trail('done', (kept, hits))

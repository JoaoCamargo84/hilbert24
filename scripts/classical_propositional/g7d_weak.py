"""G7d extension of lk_weak. Proof tuples use its occurrence identifiers
and child positions. Formulas and exported Annals data follow check_g7.
The ax tuple stands for idt (including identities with the negative end first).
"""
from dataclasses import dataclass
from itertools import combinations, product

if __package__:
    from . import lk_weak as w
    from .check_g7 import T, F, check, graph_of, cp_key, validate
    from .g7c_image import recognize
else:
    import lk_weak as w
    from check_g7 import T, F, check, graph_of, cp_key, validate
    from g7c_image import recognize

CHILD = {**w.CHILD, 'one': ()}
ARITY = {'ax': 4, 'one': 2, 'star': 1, 'mark': 3, 'W': 4, 'and': 6,
         'or0': 5, 'or1': 5, 'or2': 5, 'C': 5, 'mix': 3}


def dual(a):
    if a in (T, F):
        return F if a == T else T
    if isinstance(a, int):
        check(a != 0, 'atom', a)
        return -a
    op, l, r = a
    check(op in ('&', '|'), 'formula', a)
    return ('|' if op == '&' else '&', dual(l), dual(r))


def tensor(a):
    return isinstance(a, tuple) and (a[0] == '&' or tensor(a[1]) or tensor(a[2]))


def image(seq, data, *, full, mix):
    validate(graph_of(seq), data)
    r = recognize(seq, data)
    return (r.join_ok and (full or r.unit_ok)
            and (mix or any(map(tensor, seq)) or r.singles + r.pairs == 1))


def positions(p, path=()):
    yield path, p
    for i in CHILD[p[0]]:
        yield from positions(p[i], path + (i,))


def rename(p, names):
    """Rename the actual ports, with both uses and definitions in scope."""
    k = p[0]
    fields = {'ax': (1, 2), 'one': (1,), 'C': (1, 2, 3), 'mark': (1,),
              'and': (1, 2, 4), 'mix': (), 'W': (1,), 'star': (),
              'or0': (1, 2), 'or1': (1, 3), 'or2': (1, 2, 3)}
    for i in fields[k]:
        p = w.set_child(p, i, names.get(p[i], p[i]))
    for i in CHILD[k]:
        p = w.set_child(p, i, rename(p[i], names))
    return p


def conclusion(p, *, full=True, mix=True, marked=False):
    """Require distinct local occurrences, fresh outputs and linear premises."""
    seen = set()

    def visit(t):
        k = t[0]
        check(k in ARITY and len(t) == ARITY[k], 'syntax', t)
        check(marked or k not in ('star', 'mark'), 'ordinary', t)
        check(mix or k != 'mix', 'Mix', t)
        parts = [visit(t[i]) for i in CHILD[k]]
        ctx = {}
        for d in parts:
            check(ctx.keys().isdisjoint(d), 'linearity', t)
            ctx.update(d)
        if k in ('mix', 'star'):
            return ctx
        if k == 'mark':
            check(t[1] in ctx, 'mark', t)
            return ctx

        def new(x, a):
            check(x not in seen, 'freshness', t, x)
            dual(a)
            ctx[x] = a
            seen.add(x)

        if k == 'ax':
            check(full or isinstance(t[3], int), 'identity', t)
            new(t[1], t[3])
            new(t[2], dual(t[3]))
        elif k == 'one':
            new(t[1], T)
        elif k == 'W':
            new(t[1], t[2])
        else:
            ins = w.inputs(t)
            check(set(ins) <= ctx.keys() and len(set(ins)) == len(ins), 'inputs', t)
            if k == 'and':
                check(t[2] in parts[0] and t[4] in parts[1], 'tensor premises', t)
                a = ('&', ctx.pop(t[2]), ctx.pop(t[4]))
            elif k == 'C':
                a, b = ctx.pop(t[2]), ctx.pop(t[3])
                check(a == b and (full or isinstance(a, int) or
                      (isinstance(a, tuple) and a[0] == '&')), 'contraction', t)
            else:
                a = ('|', t[2] if k == 'or1' else ctx.pop(t[2]),
                     t[3] if k == 'or0' else ctx.pop(t[3]))
            new(t[1], a)
        return ctx

    return visit(p)


def target(ctx):
    order = sorted(ctx, key=repr)
    return tuple(ctx[z] for z in order), {z: i for i, z in enumerate(order)}


@dataclass
class Drawing:
    # A vertex is a wire with sign 0 or 1. A live top has sign 0 only.
    ctx: dict
    sites: dict
    edges: set
    forced: set

    def data(self, live=None):
        _, index = target(self.ctx)
        sites = {v: (index[z],) + path for v, (z, path) in self.sites.items()
                 if live is None or v[0] in live}
        colours = tuple(tuple((i, s) for s in (0, 1) if (i, s) in sites)
                        for i in {v[0] for v in sites})
        return sites, colours, {e for e in self.edges if e <= sites.keys()}

    def hub(self, erase=(), exhaustive=False):
        """Fixed point of whole-colour deletion. Also test the union definition."""
        seq, _ = target(self.ctx)
        labels, links = graph_of(seq)
        sites, _, edges = self.data()
        alive = {v[0] for v in sites} - self.forced - {
            v[0] for v, (z, _) in self.sites.items() if z in erase}
        nb = {v: set() for v in sites}
        for e in edges:
            x, y = e
            nb[x].add(y)
            nb[y].add(x)
        req = [(x, {y[0] for y in nb[x] if frozenset((sites[y], b)) not in links})
               for x, a in sites.items() for b in labels if frozenset((a, b)) in links]
        if exhaustive:
            union = set()
            for k in range(1, len(alive)+1):
                for picked in combinations(alive, k):
                    block = set(picked)
                    if all(x[0] not in block or block & options for x, options in req):
                        union |= block
        while True:
            dead = {x[0] for x, options in req if x[0] in alive and not alive & options}
            if not dead:
                break
            alive -= dead
        if exhaustive:
            check(alive == union, 'maximality')
        return self.data(alive)


def trace(p, **mode):
    """Identity is traced directly on its two formula graphs, independently of E."""
    ctx = conclusion(p, **mode)

    def visit(t, route):
        k = t[0]
        sites, edges, forced = {}, set(), set()
        for i in CHILD[k]:
            child, links, marks = visit(t[i], route+(i,))
            sites.update(child)
            edges |= links
            forced |= marks
        if k == 'one':
            sites[((route, ()), 0)] = (t[1], ())
        elif k == 'ax':
            labels, links = graph_of((t[3], dual(t[3])))
            vertices = {}
            for a, label in labels.items():
                if label == F:
                    continue
                v = ((route, a[1:]), int(label != T and label < 0))
                check(v not in sites, 'identity endpoints')
                sites[v] = (t[1+a[0]], a[1:])
                vertices[a] = v
            edges = {frozenset(vertices[a] for a in e) for e in links if e <= vertices.keys()}
        elif k == 'mark':
            forced.update(v[0] for v, (z, _) in sites.items() if z == t[1])
        elif k in ('or0', 'or1', 'or2', 'C', 'and'):
            ins = w.inputs(t)
            if k == 'and':
                l, r = ([v for v, (z, _) in sites.items() if z == x] for x in ins)
                edges |= {frozenset(pair) for pair in product(l, r)}
            for v, (z, s) in list(sites.items()):
                if z in ins:
                    pref = () if k == 'C' else (int(k == 'or1' or ins.index(z) == 1),)
                    sites[v] = (t[1], pref+s)
        return sites, edges, forced

    return Drawing(ctx, *visit(p, ()))


def eta(p, fresh):
    _, x, y, a = p
    if isinstance(a, int):
        return p
    if a == T:
        return ('W', y, F, ('one', x))
    if a == F:
        return ('W', x, F, ('one', y))
    x0, x1, y0, y1 = (fresh() for _ in range(4))
    l, r = ('ax', x0, y0, a[1]), ('ax', x1, y1, a[2])
    if a[0] == '&':
        return ('or2', y, y0, y1, ('and', x, x0, l, x1, r))
    return ('or2', x, x0, x1, ('and', y, y0, l, y1, r))


def prune(p, erase=()):
    """Theorem A on ordinary trees. None denotes the absent partial core."""
    fresh = w.Fresh('identity')

    def go(t, s):
        k = t[0]
        if k == 'ax':
            if isinstance(t[3], int):
                return None if {t[1], t[2]} & s else t
            return go(eta(t, fresh), s)
        if k == 'one':
            return None if t[1] in s else t
        if k == 'W':
            return go(t[3], s - {t[1]})
        if k == 'mix':
            return w.mixq(go(t[1], s), go(t[2], s))
        if k == 'and':
            _, z, x, a, y, b = t
            u = s - {z}
            if z in s:
                return w.mixq(go(a, u | {x}), go(b, u | {y}))
            l, r = go(a, u), go(b, u)
            if l is None or x not in conclusion(l):
                return w.mixq(l, go(b, u | {y}))
            if r is None or y not in conclusion(r):
                return w.mixq(go(a, u | {x}), r)
            return ('and', z, x, l, y, r)
        z, ins = t[1], w.inputs(t)
        q = go(t[-1], (s - {z}) | (set(ins) if z in s else set()))
        if q is None:
            return None
        ctx = conclusion(q)
        kept = [x for x in ins if x in ctx]
        if not kept:
            return q
        if len(kept) == len(ins):
            return t[:-1] + (q,)
        if k == 'C':
            return rename(q, {kept[0]: z})
        a = conclusion(t[-1])
        if kept == [t[2]]:
            return ('or0', z, t[2], a[t[3]], q)
        return ('or1', z, a[t[2]], t[3], q)

    return go(p, set(erase))


def restored(ctx, core):
    sub = conclusion(core) if core else {}
    check(sub.items() <= ctx.items(), 'survivors changed')
    return w.wstack({x: ctx[x] for x in ctx.keys() - sub.keys()},
                    core or ('star',))


def check_prune(p, *, full):
    t = trace(p, full=full)
    seq, _ = target(t.ctx)
    count = 0
    for size in range(len(t.ctx)+1):
        for s in combinations(t.ctx, size):
            data = t.hub(s, exhaustive=True)
            core = prune(p, s)
            check(bool(data[0]) == bool(core) and (s or core), 'empty core', p, s)
            if core:
                check(not set(s) & conclusion(core, full=full).keys(), 'retained forced port')
                check(all(u[0] != 'W' for _, u in positions(core)), 'core padding')
            padded = trace(restored(t.ctx, core), marked=not core, full=full)
            check(padded.ctx == t.ctx and cp_key(data) == cp_key(padded.data()), 'prune', p, s)
            if core:
                validate(graph_of(seq), data)
                validate(graph_of(seq), padded.data())
            count += 1
    return count


def local(p, name, fresh):
    """Forward instances of the generators used in the experiments."""
    k = p[0]
    if name == 'E':
        check(k == 'ax' and not isinstance(p[3], int), 'E')
        return eta(p, fresh)
    if name == 'D':
        check(k == 'C', 'D')
        _, x, c, d, a = p
        check(a[:2] == ('or2', c) and a[4][:2] == ('or2', d), 'D inputs')
        b = a[4]
        i, j = fresh(), fresh()
        return ('or2', x, i, j, ('C', i, a[2], b[2], ('C', j, a[3], b[3], b[4])))
    if name == 'O2':
        check(k == 'C' and p[4][0] == 'W' and p[4][1] in p[2:4], 'O2')
        [live] = set(p[2:4]) - {p[4][1]}
        return rename(p[4][3], {live: p[1]})
    if name == 'O3':
        check(k == 'or2' and p[4][0] == 'W' and p[4][1] in p[2:4], 'O3')
        _, x, a, q = p[4]
        return ('or1', p[1], a, p[3], q) if x == p[2] else ('or0', p[1], p[2], a, q)
    if name == 'O4':
        check(k == 'and' and p[3][:2] == ('W', p[2]) and p[5][:2] == ('W', p[4]), 'O4')
        return ('W', p[1], ('&', p[3][2], p[5][2]), ('mix', p[3][3], p[5][3]))
    if name == 'wun':
        check(k in ('C', 'or0', 'or1', 'or2') and p[4][0] == 'W'
              and p[4][1] not in w.inputs(p), 'wun')
        return p[4][:3] + (p[:4] + (p[4][3],),)
    if name == 'M1':
        check(k == 'and' and p[3][:2] == ('W', p[2]), 'M1')
        return p[:5] + (('mark', p[4], p[5]),)
    if name == 'truth':
        check(k == 'mark' and p[2] == ('one', p[1]), 'truth')
        return ('W', p[1], T, ('star',))
    if name == 'M3':
        check(k == 'mark' and p[2][:2] == ('W', p[1]), 'M3')
        return p[2]
    if name == 'M5':
        check(k == 'mix' and p[2] == ('star',), 'M5')
        return p[1]
    raise ValueError(name)


def step(p, path, name, fresh, *, full=True, mix=True):
    """Check the redex and every ambient endpoint, retaining empty marked states."""
    left = w.at(p, path)
    right = local(left, name, fresh)
    q = w.replace(p, path, right)
    for a, b in [(left, right), (p, q)]:
        t, u = [trace(r, full=full, mix=mix, marked=True) for r in (a, b)]
        check(t.ctx == u.ctx, 'changed conclusion', name, path, p)
        s, _ = target(t.ctx)
        x, y = t.hub(exhaustive=True), u.hub(exhaustive=True)
        check(cp_key(x) == cp_key(y), 'changed Hughes data', name, path, p)
        for r, drawing in ((a, x), (b, y)):
            if not drawing[0]:
                check(any(v[0] in ('mark', 'star') for _, v in positions(r)), 'empty ordinary')
            else:
                validate(graph_of(s), drawing)
        if name in ('D', 'E'):
            check(cp_key(t.data()) == cp_key(u.data()), 'changed initial trace', name)
            counts = [sum(v[0] == 'mix' for _, v in positions(r)) for r in (a, b)]
            check(counts[0] == counts[1], 'Mix count', name)
    return q

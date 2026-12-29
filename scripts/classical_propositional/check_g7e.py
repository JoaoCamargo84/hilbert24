"""G7e. Cuts with formula units on named families and seeded samples.

Run with python -B scripts/classical_propositional/check_g7e.py. The samples are determined by the
seed and by the number of cases, never by the clock. Every graph passes the
Annals validator of check_g7 before the image test of g7c_image reads it.
"""
from collections import Counter
from itertools import permutations, product
import random

if __package__:
    from . import compound_cut as free
    from . import unit_cut as u
    from .check_g8c import components, prufer
    from .check_g8c_pilot import extra_pair
    from .unit_cut import T, F, dual, proof
else:
    import compound_cut as free
    import unit_cut as u
    from check_g8c import components, prufer
    from check_g8c_pilot import extra_pair
    from unit_cut import T, F, dual, proof

SEED = 705
P, Q = 1, 2
GUARD = ('&', T, P)
FORMULAS = [P, T, F, GUARD, ('&', P, T), ('&', T, T), ('&', F, T), ('&', P, F),
            ('&', ('|', T, P), P), ('&', ('|', F, P), T), ('&', ('|', P, T), ('|', T, F)),
            ('&', P, GUARD), ('&', GUARD, ('|', T, -P)), ('|', GUARD, F),
            ('&', ('|', ('&', T, T), F), P), ('&', ('|', GUARD, ('&', P, T)), P)]


# Ordinary rules on graphs. The distinguished root of a proof is root 0.

def truth():
    return proof((T,), [(0,)])


def axiom(a):
    return proof((a, -a), [(0,), (1,)], [(0, 1)])


def weaken(g, f, at=0):
    return u.route(g, g.seq[:at] + (f,) + g.seq[at:],
                   [(i+int(i >= at),) for i in range(len(g.seq))])


def fuse(g, i, j, f, left, right):
    """Replace roots i and j by a new root 0. Its paths are left and right."""
    rest = [k for k in range(len(g.seq)) if k not in (i, j)]
    return u.route(g, (f, *(g.seq[k] for k in rest)),
                   [left if k == i else right if k == j else (1+rest.index(k),)
                    for k in range(len(g.seq))])


def contract(g, i, j):
    assert g.seq[i] == g.seq[j]
    return fuse(g, i, j, g.seq[i], (0,), (0,))


def disjoin(g, i, j):
    return fuse(g, i, j, ('|', g.seq[i], g.seq[j]), (0, 0), (0, 1))


def tensor(l, i, r, j):
    g, n = u.disjoint(l, r), len(l.seq)
    new = {frozenset(e) for e in product(g.fibre(i), g.fibre(n+j))}
    g = fuse(g._replace(edges=g.edges | new), i, n+j, ('&', l.seq[i], r.seq[j]), (0, 0), (0, 1))
    return u.hub(g)


def small(rng):
    return rng.choice((truth(), axiom(rng.choice((P, -P, Q))), truth()))


def tidy(rng, g, first=1):
    """Contract some equal roots from position first onwards."""
    while rng.random() < .7:
        same = [(i, j) for i in range(first, len(g.seq)) for j in range(i+1, len(g.seq))
                if g.seq[i] == g.seq[j]]
        if not same:
            break
        i, j = rng.choice(same)
        g = u.route(g, g.seq[:j] + g.seq[j+1:],
                    [(i,) if k == j else (k-int(k > j),) for k in range(len(g.seq))])
    return g


def join(rng, l, r, link):
    """Two proofs over one Mix or one tensor of context roots. Give the
    positions of the two distinguished roots."""
    if len(l.seq) > 1 and len(r.seq) > 1 and rng.random() < link:
        i, j = rng.randrange(1, len(l.seq)), rng.randrange(1, len(r.seq))
        return tensor(l, i, r, j), 1, len(l.seq)
    return u.disjoint(l, r), 0, len(l.seq)


def prove(rng, f, depth=2):
    """A random proof of full LK with f at root 0 and a small context."""
    kind = rng.random()
    if depth > 0 and kind < .35:
        g, i, j = join(rng, prove(rng, f, depth-1), prove(rng, f, depth-1), .5)
        return tidy(rng, contract(g, i, j))
    if f == F or kind > .85:
        g = small(rng) if rng.random() < .6 else u.disjoint(small(rng), small(rng))
        return tidy(rng, weaken(g, f))
    if f == T:
        g = truth()
    elif u.literal(f):
        g = axiom(f)
    elif f[0] == '&':
        g = tensor(prove(rng, f[1], depth-1), 0, prove(rng, f[2], depth-1), 0)
    else:
        side = rng.random()
        if side < .6:
            k = int(side >= .3)
            g = weaken(prove(rng, f[1+k], depth-1), f[2-k], 1-k)
            g = disjoin(g, 0, 1)
        else:
            g, i, j = join(rng, prove(rng, f[1], depth-1), prove(rng, f[2], depth-1), .6)
            g = disjoin(g, i, j)
    if rng.random() < .3:
        g = u.disjoint(g, small(rng))
    if rng.random() < .15:
        g = weaken(g, rng.choice((F, T, P, ('&', T, T))), rng.randrange(1, len(g.seq)+1))
    return tidy(rng, g)


def shuffled(rng, g):
    names = rng.sample(range(len(g.site)), len(g.site))
    return u.rename(g, {x: ('new', i) for x, i in zip(g.site, names)})


# Tests on one graph and on one cut.

def full_ok(g):
    u.validate(g)
    r = u.image(g)
    assert r.join_ok and r.pairs + r.singles == len(u.colours(g))
    return r


def weak_ok(g):
    r = full_ok(g)
    assert r.unit_ok and u.decide(g, full=False)
    return r


def swapped(g, n):
    """Exchange the residual contexts, the first of length n."""
    m = len(g.seq)-n
    return u.route(g, g.seq[n:] + g.seq[:n], [((i+m) % (n+m),) for i in range(n+m)])


def same_classes(gs, hs):
    return (len(gs) == len(hs)
            and all(sum(u.isomorphic(g, h) for h in hs) == 1 for g in gs))


def every(x, y, a=0, b=0):
    """All classes of a cut in the full and in the weak calculus."""
    full = u.outcomes(x, a, y, b)
    for g in full:
        full_ok(g)
    weak = u.distinct(map(u.collapse, full))
    for g in weak:
        weak_ok(g)
    return full, weak


def sizes(gs):
    return sorted(len(g.site) for g in gs)


# Section 1. The families of the goal, with the exact number of classes.

def named():
    """Name, premises, their membership in LK*W, and the sizes of all classes."""
    pair = [(1,), (2,)], [(0, 1)]
    blank = proof((F, Q, -Q), *pair)
    guard = proof((GUARD, -P), [(0, 0), (0, 1), (1,)], [(1, 2)], [(0, 1)])
    default = proof((dual(GUARD), P), [(0, 1), (1,)], [(0, 1)])
    yield 'lone truth', truth(), weaken(truth(), F), True, True, [1], [1]
    yield 'two blanks', proof((T, P, -P), *pair), blank, True, True, [2, 2], [2, 2]
    yield 'doubled port', proof((T,), [(0,), (0,)]), blank, False, True, [2], [2]
    yield 'doubled beside', proof((T, T), [(1,), (1,)]), blank, False, True, [2, 2], [1, 2]
    yield ('copied singleton',
           proof((P, ('&', -P, -P)), [(0,), (1, 0), (0,), (1, 1)], [(0, 1), (2, 3)], [(1, 3)]),
           proof((-P, P, T), [(0,), (1,), (2,)], [(0, 1)]), True, True, [5, 6], [5])
    yield 'guard', guard, default, True, True, [2], [2]
    yield 'guard blank', guard, weaken(axiom(P), dual(GUARD)), True, True, [2], [2]
    yield ('guard and mix',
           proof((GUARD, Q, -Q, -P), [(0, 0), (0, 1), (3,), (1,), (2,)], [(1, 2), (3, 4)],
                 [(0, 1)]), default, True, True, [2, 4], [2, 4])
    yield ('guard copies',
           proof((GUARD, ('&', -P, -P)), [(0, 0), (0, 1), (1, 0), (0, 0), (0, 1), (1, 1)],
                 [(1, 2), (4, 5)], [(0, 1), (3, 4), (2, 5)]),
           proof((dual(GUARD), P, T), [(0, 1), (1,), (2,)], [(0, 1)]), True, True, [6], [5])
    # The cut formula or its dual has no slice without F, so one port is blank.
    yield ('hollow left', weaken(axiom(Q), ('&', T, F)), proof((('|', F, T),), [(0, 1)]),
           True, True, [2], [2])
    yield ('hollow right', proof((('&', T, T),), [(0, 0), (0, 1)], [], [(0, 1)]),
           weaken(axiom(Q), ('|', F, F)), True, True, [2], [2])


def families():
    stats = Counter()
    for name, x, y, wx, wy, full, weak in named():
        for g, w in ((x, wx), (y, wy)):
            full_ok(g)
            assert u.decide(g, full=False) == w, (name, 'input')
        fs, ws = every(x, y)
        assert (sizes(fs), sizes(ws)) == (full, weak), (name, sizes(fs), sizes(ws))
        # Reversing the inputs exchanges the contexts and nothing else.
        back, _ = every(y, x)
        assert same_classes([swapped(g, len(x.seq)-1) for g in fs], back), name
        stats['families'] += 1
        stats['full classes'] += len(fs)
        stats['weak classes'] += len(ws)
        stats['fewer weak classes'] += len(ws) < len(fs)
        stats['weak inputs, output outside'] += (
            wx and wy and any(not u.decide(g, full=False) for g in fs))
    return stats


def identity():
    """A cut with a literal identity returns its input. At T it erases."""
    x = proof((P, ('&', -P, -P), T), [(0,), (1, 0), (0,), (1, 1), (2,)],
              [(0, 1), (2, 3)], [(1, 3)])
    z, = u.outcomes(x, 0, proof((-P, P), [(0,), (1,)], [(0, 1)]), 0)
    assert u.isomorphic(u.route(x, x.seq[1:] + x.seq[:1], [(2,), (0,), (1,)]), z)
    x = proof((T, P, -P), [(0,), (1,), (2,)], [(1, 2)])
    full, weak = every(x, weaken(truth(), F))
    assert sizes(full) == sizes(weak) == [1] and len(x.site) == 3


# Section 2. Hollow formulas.

def formulas(n):
    """All formulas with n connectives over p, its dual and the constants."""
    if n == 0:
        yield from (P, -P, T, F)
    for k in range(n):
        for op, a, b in product('&|', list(formulas(k)), list(formulas(n-1-k))):
            yield op, a, b


def hollow(f):
    if not isinstance(f, tuple):
        return f == F
    return (any if f[0] == '&' else all)(map(hollow, f[1:]))


def live(f):
    """A proof hitting its root 0, for a formula that is not hollow."""
    if f == T:
        return truth()
    if u.literal(f):
        return axiom(f)
    a, b = f[1:]
    if f[0] == '&':
        return tensor(live(a), 0, live(b), 0)
    k = int(hollow(a))
    return disjoin(weaken(live(f[1+k]), f[2-k], 1-k), 0, 1)


def hollows():
    stats = Counter()
    for f in (f for n in range(3) for f in formulas(n)):
        stats['formulas'] += 1
        assert not (hollow(f) and hollow(dual(f)))
        if hollow(f):
            stats['hollow'] += 1
            g = live(dual(f))
            # The dual can be live, and then the cut keeps the blank premise.
            zs, _ = every(weaken(axiom(Q), f), g)
            assert g.fibre(0) and sizes(zs) == [2]
        else:
            g = live(f)
            weak_ok(g)
            assert g.fibre(0)
    return stats


# Section 3. Seeded single cuts.

def sample(rng, most, blank):
    """Two proofs with dual roots at position 0 and at most most vertices each.
    Both ports are hit, except in the given share of the cases."""
    free = rng.random() < blank
    while True:
        f = rng.choice(FORMULAS)
        x, y = prove(rng, f), prove(rng, dual(f))
        if max(len(x.site), len(y.site)) <= most and (free or x.fibre(0) and y.fibre(0)):
            return (x, y) if rng.random() < .5 else (y, x)


def strategies(cases=600, seed=SEED):
    """Four strategies per cut. Compare with the unit-free calculus and with
    the calculation on inputs without twins."""
    rng, stats = random.Random(seed), Counter()
    for _ in range(cases):
        x, y = sample(rng, 9, .1)
        stats['both ports live'] += bool(x.fibre(0) and y.fibre(0))
        for g in (x, y):
            stats['inputs outside LK*W'] += not full_ok(g).unit_ok
        cx, cy = u.collapse(x), u.collapse(y)
        weak_ok(cx), weak_ok(cy)
        sx, sy = shuffled(rng, x), shuffled(rng, y)
        for copy, reverse in product((0, 1), repeat=2):
            how = dict(copy=copy, reverse=reverse)
            stages = []
            z = u.eliminate(x, 0, y, 0, check=stages.append, **how)
            stats['cuts'] += 1
            stats['largest output'] = max(stats['largest output'], len(z.site))
            for g in stages:
                full_ok(g)
                stats['states'] += 1
            old = {s[1:] for g in (x, y) for s in g.site.values() if s[0]}
            assert all(s[1:] in old for s in z.site.values())
            assert u.isomorphic(z, u.eliminate(sx, 0, sy, 0, **how))
            w = u.collapse(z)
            weak_ok(w)
            assert u.isomorphic(w, u.collapse(z, pick=lambda block: block[-1]))
            stats['outputs with twins'] += len(w.site) < len(z.site)
            old = free.eliminate(u.theta(x), 0, u.theta(y), 0, **how)
            assert u.isomorphic(u.theta(z), old)
            stats['unit-free agreements'] += 1
            v = u.collapse(u.eliminate(cx, 0, cy, 0, **how))
            assert u.isomorphic(w, v)
            stats['collapsed inputs agree'] += 1
    return stats


def exhaustive(cases=300, seed=SEED+1):
    """All classes of small cuts."""
    rng, stats = random.Random(seed), Counter()
    for _ in range(cases):
        x, y = sample(rng, 7, .1)
        full, weak = every(x, y)
        stats['cuts'] += 1
        stats['full classes'] += len(full)
        stats['weak classes'] += len(weak)
        stats['fewer weak classes'] += len(weak) < len(full)
        stats['several classes'] += len(full) > 1
        for copy, reverse in product((0, 1), repeat=2):
            z = u.eliminate(x, 0, y, 0, copy=copy, reverse=reverse)
            assert sum(u.isomorphic(z, g) for g in full) == 1
        assert same_classes(full, u.outcomes(shuffled(rng, x), 0, shuffled(rng, y), 0))
        back = u.outcomes(y, 0, x, 0)
        assert same_classes([swapped(g, len(x.seq)-1) for g in full], back)
        assert same_classes(weak, u.distinct(map(
            u.collapse, u.outcomes(u.collapse(x), 0, u.collapse(y), 0))))
        if not x.fibre(0) or not y.fibre(0):
            stats['blank ports'] += 1
            legal = [u.erase(x, 0, y, 0, k) for k, g in enumerate((x, y)) if not g.fibre(0)]
            assert same_classes(full, u.distinct(legal))
    return stats


# Section 4. Finite trees with permanent names (vertex, local root).

class Tree:
    def __init__(self, proofs, cuts):
        self.proofs, self.cuts = tuple(proofs), dict(cuts)
        self.formulas = {(v, i): f for v, g in enumerate(self.proofs)
                         for i, f in enumerate(g.seq)}
        ports = [r for c in self.cuts.values() for r in c]
        assert len(set(ports)) == len(ports)
        assert all(dual(self.formulas[a]) == self.formulas[b] for a, b in self.cuts.values())
        assert len(self.partition(self.cuts)) == 1
        self.external = tuple(r for r in self.formulas if r not in ports)

    def partition(self, done):
        return components(range(len(self.proofs)),
                          [tuple(r[0] for r in self.cuts[e]) for e in done])

    def start(self, change=lambda g: g):
        return [(tuple((v, i) for i in range(len(g.seq))), change(g))
                for v, g in enumerate(self.proofs)]

    @staticmethod
    def records(block):
        roots, g = block
        return {(roots[i], *path) for i, *path in g.site.values()}

    def check(self, blocks, pending):
        """One block per component, with exactly its own remaining roots."""
        gone = {r for e in self.cuts.keys() - pending for r in self.cuts[e]}
        parts = self.partition(self.cuts.keys() - pending)
        assert len(blocks) == len(parts) == len(pending) + 1
        for part in parts:
            (roots, g), = (b for b in blocks if {r[0] for r in b[0]} <= part)
            assert len(roots) == len(set(roots))
            assert set(roots) == {r for r in self.formulas if r[0] in part} - gone
            assert g.seq == tuple(self.formulas[r] for r in roots)

    def step(self, blocks, e, cut):
        """Contract the edge e by the function cut, which returns one proof."""
        a, b = self.cuts[e]
        x, = (c for c in blocks if a in c[0])
        y, = (c for c in blocks if b in c[0])
        assert x is not y
        i, j = x[0].index(a), y[0].index(b)
        roots = x[0][:i] + x[0][i+1:] + y[0][:j] + y[0][j+1:]
        new = roots, cut(x[1], i, y[1], j)
        # Every surviving vertex keeps its root and its path.
        assert self.records(new) <= self.records(x) | self.records(y)
        return [c for c in blocks if c is not x and c is not y] + [new]

    def output(self, blocks):
        (roots, g), = blocks
        return u.route(g, tuple(self.formulas[r] for r in self.external),
                       [(self.external.index(r),) for r in roots])

    def classes(self, order, weak=False):
        """All outputs of one order up to isomorphism over the boundary."""
        states, pending = [self.start()], set(self.cuts)
        for e in order:
            pending.discard(e)
            new = []
            for s in states:
                a, b = self.cuts[e]
                (xr, x), = (c for c in s if a in c[0])
                (yr, y), = (c for c in s if b in c[0])
                zs = u.outcomes(x, xr.index(a), y, yr.index(b))
                for z in u.distinct(map(u.collapse, zs)) if weak else zs:
                    (weak_ok if weak else full_ok)(z)
                    t = self.step(s, e, lambda *_: z)
                    self.check(t, pending)
                    if not any(all(u.isomorphic(g, h) for (_, g), (_, h) in zip(t, k))
                               for k in new):
                        new.append(t)
            states = new
        return u.distinct(map(self.output, states))


def chain():
    """The middle proof hits a pending truth port. Local addresses overlap
    and the external formulas are -p, p, -p, p."""
    left = proof((F, -P, P), [(1,), (2,)], [(0, 1)])
    middle = proof((T, GUARD, -P), [(0,), (1, 0), (1, 1), (2,)], [(2, 3)], [(1, 2)])
    right = proof((dual(GUARD), P), [(0, 1), (1,)], [(0, 1)])
    return Tree([left, middle, right], {'e': ((0, 0), (1, 0)), 'f': ((1, 1), (2, 0))})


def separation():
    """The unit-free chain of G8c."""
    left = proof((P, -P, -P), [(0,), (1,), (0,), (2,)], [(0, 1), (2, 3)])
    return Tree([left, extra_pair(-P, 3), extra_pair(-P, 4)],
                {'e': ((0, 0), (1, 0)), 'f': ((1, 1), (2, 0))})


def orders():
    """Exact classes of both orders, in both calculi."""
    found = {}
    for name, tree in (('constant', chain()), ('unit-free', separation())):
        for weak in (False, True):
            ef, fe = (tree.classes(o, weak) for o in ('ef', 'fe'))
            few, many = sorted((ef, fe), key=len)
            assert all(any(u.isomorphic(g, h) for h in many) for g in few)
            found[name, weak] = len(ef), len(fe)
        if name == 'constant':
            seen = {frozenset(tree.external[i] for i, in g.site.values()) for g in fe}
            assert seen == {frozenset({(0, 1), (0, 2)}), frozenset({(1, 2), (2, 1)})}
    assert found == {('constant', False): (1, 2), ('constant', True): (1, 2),
                     ('unit-free', False): (4, 2), ('unit-free', True): (4, 2)}
    return found


CUTS = [P, -P, T, F, T, F, GUARD, dual(GUARD), ('&', T, T), ('|', F, F)]


def decorate(rng, n, pairs):
    """A proof at every vertex, one random formula on every edge."""
    ports = [[] for _ in range(n)]
    for e, (a, b) in enumerate(pairs):
        f = rng.choice(CUTS)
        ports[a].append((e, f))
        ports[b].append((e, dual(f)))
    proofs, where = [], {}
    for v, wanted in enumerate(ports):
        g = small(rng)
        for e, f in wanted:
            h = prove(rng, f, 1)
            where.update({(d, v): i+len(h.seq) for d, w in where if w == v
                          for i in (where[d, v],)})
            where[e, v] = 0
            g = u.disjoint(h, g)
        proofs.append(g)
    return Tree(proofs, {e: ((a, where[e, a]), (b, where[e, b]))
                         for e, (a, b) in enumerate(pairs)})


def trees(rounds=10, seed=SEED+2):
    """Every labelled tree with at most four vertices, in every order. One
    random strategy per edge, repeated on inputs with new vertex names. The
    weak run removes twins at the start and after every step."""
    rng, stats = random.Random(seed), Counter()
    for n in range(1, 5):
        for code in product(range(n), repeat=max(n-2, 0)):
            pairs = list(prufer(n, code)) or []
            for _ in range(rounds):
                tree = decorate(rng, n, pairs)
                stats['trees'] += 1
                for order in permutations(tree.cuts):
                    stats['orders'] += 1
                    plain = tree.start()
                    renamed = tree.start(lambda g: shuffled(rng, g))
                    thin = tree.start(u.collapse)
                    pending = set(tree.cuts)
                    tree.check(plain, pending)
                    for _, g in plain:
                        full_ok(g)
                    for e in order:
                        how = dict(copy=rng.randrange(2), reverse=bool(rng.randrange(2)))

                        def cut(x, a, y, b):
                            return u.eliminate(x, a, y, b, **how)

                        before = {r: len(g.fibre(i)) for rs, g in plain
                                  for i, r in enumerate(rs)}
                        plain, renamed = (tree.step(s, e, cut) for s in (plain, renamed))
                        thin = tree.step(thin, e, lambda *c: u.collapse(cut(*c)))
                        pending.remove(e)
                        tree.check(plain, pending)
                        waiting = {r for d in pending for r in tree.cuts[d]}
                        for (rs, g), (ss, h) in zip(plain, renamed):
                            assert rs == ss and u.isomorphic(g, h)
                        rs, g = plain[-1]
                        full_ok(g)
                        weak_ok(thin[-1][1])
                        assert u.isomorphic(u.collapse(g), thin[-1][1])
                        stats['weak runs smaller'] += len(thin[-1][1].site) < len(g.site)
                        stats['largest state'] = max(stats['largest state'], len(g.site))
                        for i, r in enumerate(rs):
                            if r in waiting:
                                now = len(g.fibre(i))
                                stats['pending port emptied'] += before[r] > 0 == now
                                stats['pending port copied'] += now > before[r]
                        stats['steps'] += 1
                    assert not pending and len(plain) == 1
                    tree.output(plain)
    return stats


def suite():
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are enabled')
    yield 'Families', dict(families())
    identity()
    yield 'Hollow formulas', dict(hollows())
    yield 'Classes of the orders ef, fe', {
        f'{name}, {"weak" if weak else "full"}': c for (name, weak), c in orders().items()}
    yield 'Strategies', dict(strategies())
    yield 'All classes', dict(exhaustive())
    yield 'Trees', dict(trees())


if __name__ == '__main__':
    print('Seeds', SEED, SEED+1, SEED+2)
    for title, counts in suite():
        print(title, counts)
    print('mismatches 0')

"""Bounded replays for G8g. Run without -O. Use --trace NAME for one example.

The derivations are written rule by rule, never assembled from a tree of
cut-free proofs. For each one the attainable graph classes are computed
from its rules. The strategy then runs along every schedule. After every
phase the derivations that are left still have the same classes, and at
the end the drawings are exactly these classes.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product
from math import factorial
import random

if __package__:
    from . import derivation_cut as d, stepwise_play as play, unit_cut as u
    from .check_g8c import prufer
    from .check_g8f import show
    from .derivation_cut import cut, front, judge, label, mix, places, tensor
    from .unit_cut import F, T, dual, literal
else:
    import derivation_cut as d
    import stepwise_play as play
    import unit_cut as u
    from check_g8c import prufer
    from check_g8f import show
    from derivation_cut import cut, front, judge, label, mix, places, tensor
    from unit_cut import F, T, dual, literal


SEED = 808
BOUND = 1500


class Checks:
    def __init__(self, seed=SEED):
        self.stats, self.lines, self.rng = Counter(), [], random.Random(seed)

    def say(self, *words):
        self.lines.append(' '.join(map(str, words)))

    def merge(self, other):
        for k, n in other.stats.items():
            self.stats[k] = max(self.stats[k], n) if k.startswith('most_') else self.stats[k]+n


# Named derivations.

def ax(f):
    """An axiom with the literal f at the head."""
    return front(int(f < 0), ('ax', abs(f)))


def both(i, j, p):
    """Bring two occurrences to the head."""
    rest = [k for k in range(len(judge(p))) if k not in (i, j)]
    order = i, j, *rest
    return p if order == tuple(sorted(order)) else ('ex', order, p)


def contract(i, j, p):
    return 'ctr', both(i, j, p)


def par(i, j, p):
    return 'par', both(i, j, p)


def identity(f):
    """The compound identity, with f at the head and its dual behind it."""
    if literal(f):
        return ax(f)
    if f[0] == '|':
        return front(1, identity(dual(f)))
    p = tensor(identity(f[1]), identity(f[2]))
    return front(1, par(1, 2, p))


def grid(a):
    """a and -a & -a, where a is contracted."""
    return contract(1, 2, tensor(ax(-a), ax(-a)))


def pair(a, b):
    return mix(ax(a), ax(b))


def bracketings():
    """The four versus two example of G8c and G8e in both bracketings."""
    x = contract(0, 2, pair(1, 1))
    y, z = pair(-1, 2), pair(-1, 3)
    return rotation(x, y, z, 0)


def rotation(x, y, z, j):
    """Three proofs. x and y are cut on their heads, and the head of z is
    cut against the occurrence j behind the head of y. Both bracketings
    have the same ordered conclusion."""
    n = len(judge(x))-1
    return (label(cut(front(n+j, cut(x, y)), z)),
            label(cut(x, cut(front(1+j, y), z))))


def rotation_left(x, y, z, j):
    """The same if the occurrence j belongs to x."""
    a, b, c = (len(judge(t))-1 for t in (x, y, z))
    second = cut(cut(front(1+j, x), z), y)
    order = *range(a-1), *range(a-1+c, a-1+c+b), *range(a-1, a-1+c)
    return (label(cut(front(j, cut(x, y)), z)),
            label(second if order == tuple(range(len(order))) else ('ex', order, second)))


def examples():
    """Every situation that the goal asks for, by name."""
    twist = cut(grid(1), grid(-1))
    f, _ = judge(twist)
    x = par(0, 2, pair(1, 1))
    first, second = bracketings()
    yield 'base', grid(1)
    yield 'twist', twist
    yield 'ex', front(1, twist)
    yield 'wk', ('wk', 2, twist)
    yield 'par', ('par', twist)
    yield 'ctr', contract(0, 2, mix(twist, ('wk', f, ax(2))))
    yield 'tensor left', tensor(twist, ax(2))
    yield 'tensor right', tensor(ax(2), twist)
    yield 'mix left', mix(twist, ax(2))
    yield 'mix right', mix(ax(2), twist)
    yield 'cut left', cut(twist, x)
    yield 'cut right', cut(x, twist)
    yield 'both branches', tensor(twist, front(1, twist))
    yield 'overlap', tensor(twist, twist)
    # Three cuts. Each of the later two is on a formula that was returned.
    yield 'chain', cut(front(4, first), pair(-1, 4))
    # The first cut meets a weakening and erases the axiom on 1. The port of
    # the second cut has then lost its only hit.
    lost = cut(pair(2, 1), ('wk', -2, ax(3)))
    yield 'blank port', cut(front(1, lost), ax(-1))
    yield 'damage', tensor(front(1, lost), pair(4, 5))
    # Two occurrences come back from a cut. They are contracted and cut again.
    back = contract(0, 1, cut(contract(0, 2, pair(1, 1)), pair(-1, 2)))
    yield 'returned', back
    yield 'returned and cut', cut(back, grid(1))
    yield 'identity', cut(identity(('|', 1, 1)), twist)
    yield 'first bracketing', first
    yield 'second bracketing', second


# Random derivations by their last rule.

PLAIN = [1, 2, ('&', 1, 2), ('&', 1, -1), ('&', ('|', 1, 2), -1)]
UNITS = [1, T, ('&', T, 1), ('&', 1, F), ('&', ('|', T, 1), -1), ('&', T, T)]


class Maker:
    """prove gives a derivation with one formula at the head, a random
    context and a given number of cuts at random places."""

    def __init__(self, rng, units=False, slim=False):
        self.rng, self.units, self.slim = rng, units, slim
        pool = UNITS if units else PLAIN
        self.pool = pool+[dual(f) for f in pool]

    def leaf(self):
        if self.units and self.rng.random() < .5:
            return 'one',
        return ax(self.rng.choice((1, -1, 2)))

    def allowed(self, f):
        """LK*W contracts literals and conjunctions only."""
        return not self.slim or literal(f) or f[0] == '&'

    def prove(self, f, cuts, depth):
        kinds = {'cut': 4*bool(cuts), 'ctr': 2*(depth > 0 and self.allowed(f)),
                 'wk': .6*(depth > 0), 'intro': 4}
        if f == F:
            kinds.update(intro=0, wk=1)
        elif cuts and (literal(f) or f == T):
            kinds['intro'] = 0
        kind, = self.rng.choices(list(kinds), kinds.values())
        return self.vary(getattr(self, kind)(f, cuts, depth-1))

    def divide(self, n):
        k = self.rng.randrange(n+1)
        return k, n-k

    def cut(self, f, cuts, depth):
        a, b = self.divide(cuts-1)
        x = self.prove(f, a, depth)
        if len(judge(x)) == 1 or self.rng.random() < .15:
            x = front(1, ('wk', self.rng.choice(self.pool), x))
        i = self.rng.randrange(1, len(judge(x)))
        y = self.prove(dual(judge(x)[i]), b, depth)
        x = front(i, x)
        return cut(x, y) if self.rng.randrange(2) else front(len(judge(y))-1, cut(y, x))

    def join(self, x, y):
        """Two proofs over one Mix or one tensor. Return the place of the
        second head. The first one is before it."""
        n, m = len(judge(x)), len(judge(y))
        if n > 1 and m > 1 and self.rng.random() < .4:
            i, j = self.rng.randrange(1, n), self.rng.randrange(1, m)
            return tensor(front(i, x), front(j, y)), 1, n
        return mix(x, y), 0, n

    def ctr(self, f, cuts, depth):
        a, b = self.divide(cuts)
        p, i, j = self.join(self.prove(f, a, depth), self.prove(f, b, depth))
        return contract(i, j, p)

    def wk(self, f, cuts, depth):
        g = self.rng.choice([g for g in self.pool if g != F])
        return 'wk', f, self.prove(g, cuts, depth) if cuts or depth > 0 else self.leaf()

    def intro(self, f, cuts, depth):
        if f == T:
            return 'one',
        if literal(f):
            return ax(f)
        a, b = self.divide(cuts)
        if f[0] == '&':
            return tensor(self.prove(f[1], a, depth), self.prove(f[2], b, depth))
        if self.rng.random() < .6:
            k = self.rng.randrange(2)
            k = 1-k if f[1+k] == F else k
            p = 'wk', f[2-k], self.prove(f[1+k], cuts, depth)
            return par(1-k, k, p)
        p, i, j = self.join(self.prove(f[1], a, depth), self.prove(f[2], b, depth))
        return par(i, j, p)

    def vary(self, p):
        """Rules on the context. The head stays."""
        rng = self.rng
        if rng.random() < .15:
            p = mix(p, self.leaf())
        if rng.random() < .15:
            p = front(1, ('wk', rng.choice(self.pool), p))
        l = judge(p)
        same = [(i, j) for i in range(1, len(l)) for j in range(i+1, len(l))
                if l[i] == l[j] and self.allowed(l[i])]
        if same and rng.random() < .5:
            p = front(1, contract(*rng.choice(same), p))
        n = len(judge(p))
        if n > 2 and rng.random() < .2:
            p = 'ex', (0, *rng.sample(range(1, n), n-1)), p
        return p


def weight(p):
    """The number of axioms."""
    return 1 if p[0] in d.AXIOMS else sum(weight(q) for _, q in d.premises(p))


def samples(checks, cases, largest, **kind):
    """Random derivations up to a number of axioms. Most of those with only
    one class are left out, since most derivations have only one."""
    maker, rng = Maker(checks.rng, **kind), checks.rng
    while cases:
        p = label(maker.prove(rng.choice(maker.pool), rng.choice((1, 2, 2, 3, 3)),
                              rng.choice((1, 2))))
        if weight(p) <= largest and len(judge(p)) <= 9:
            checks.stats['random derivations written'] += 1
            if len(d.classes(p)) > 1 or rng.random() < .1:
                cases -= 1
                yield p


def size(p):
    """The number of inferences without the exchanges."""
    return (p[0] != 'ex')+sum(size(q) for _, q in d.premises(p))


def small(n):
    """All derivations with at most n inferences over one atom. Exchanges
    bring the active occurrences to the head and are not counted."""
    table = {1: [ax(1)]}
    for k in range(2, n+1):
        new = table[k] = []
        for p in table[k-1]:
            l = judge(p)
            new += [('wk', f, p) for f in (1, -1)]
            for i, j in permutations(range(len(l)), 2):
                new.append(par(i, j, p))
                if i < j and l[i] == l[j]:
                    new.append(contract(i, j, p))
        for a in range(1, k-1):
            for p, q in product(table[a], table[k-1-a]):
                new.append(mix(p, q))
                for i, j in product(range(len(judge(p))), range(len(judge(q)))):
                    x, y = front(i, p), front(j, q)
                    new.append(tensor(x, y))
                    if judge(x)[0] == dual(judge(y)[0]):
                        new.append(cut(x, y))
    return [label(p) for k in table for p in table[k]]


# Coverage.

def active(p):
    """The occurrences that have an axiom above them."""
    op = p[0]
    if op in d.AXIOMS:
        return (True,)*len(judge(p))
    if op in d.BINARY:
        l, m = active(p[2]), active(p[3])
        return l+m if op == 'mix' else (l[0] or m[0],)*(op == 'tensor')+l[1:]+m[1:]
    l = active(p[-1])
    if op == 'ex':
        return d.syn.act(p[1], l)
    return (False,)+l if op == 'wk' else (l[0] or l[1],)+l[2:]


def plain(p):
    """The same derivation without the names of its cuts."""
    if p[0] in d.AXIOMS:
        return p
    n = 2 if p[0] in d.BINARY else len(p)-1
    return p[:n]+tuple(plain(q) for _, q in d.premises(p))


def nodes(p):
    yield p
    for _, q in d.premises(p):
        yield from nodes(q)


def coverage(p, stats):
    ps = places(p)
    stats[f'derivations with {len(ps)} cuts'] += 1
    nested = [1+sum(d.inner(b, a) for b in ps) for a in ps]
    stats['most_nested cuts'] = max(stats['most_nested cuts'], *nested, 0)
    twice = Counter(plain(c) for _, _, c in d.cuts(p))
    stats['the same cut at two places'] += max(twice.values(), default=0) > 1
    for q in nodes(p):
        op, sides = q[0], d.premises(q)
        for i, r in sides:
            if r[0] == 'cut':
                stats[f'cut above {op}'+(' left', ' right')[i-2]*(op in d.BINARY)] += 1
        if op == 'tensor' and not any(d.free(r) for _, r in sides):
            stats['cuts in both premises of a tensor'] += 1
        if op == 'ctr':
            r = q[1]
            while r[0] == 'ex':
                r = r[2]
            stats['a contraction of two returned occurrences'] += r[0] == 'cut'
        if op == 'cut':
            stats['a live port that goes blank'] += any(
                active(r)[0] and not d.free(r) and any(not g.fibre(0) for g in d.classes(r))
                for _, r in sides)


# One derivation.

def reach(p, order, look=None):
    """The derivations after the phases at these places. With look the
    classes of all of them together stay the same."""
    found = [p]
    for place in order:
        found = [q for r in found for q in d.after(r, place)]
        if look:
            look(found)
    return found


def agree(p, checks, *, goal=None, bound=None):
    """The outcomes of every schedule are the classes of the derivation. All
    choices of the strategy are followed, up to a number of new states."""
    stats, gs, new = checks.stats, d.classes(p), Counter()
    ps = places(p)
    orders = sorted(d.extensions(ps))
    goal = gs if goal is None else goal

    def look(found):
        left = [g for q in found for g in d.classes(q)]
        assert d.same([left[k] for k in d.kinds(left)], gs), 'a phase changed the classes'
        new['checkpoints'] += 1

    stats['most_classes'] = max(stats['most_classes'], len(gs))
    stats['most_vertices'] = max(stats['most_vertices'], *(len(g.site) for g in gs))
    d.budget(bound)
    try:
        first = None
        for order in orders:
            found = reach(p, order, look if goal is gs else None)
            ends = [d.drawing(q) for q in found]
            assert d.same([ends[k] for k in d.kinds(ends)], goal), 'other outcomes'
            # The same choices give the same code in every order.
            first = first or set(found)
            assert first == set(found), 'the order is visible'
            new['schedules'] += 1
        # The orders of ready cuts are the linear extensions.
        assert sorted(d.schedules(p, lambda q, a: next(d.after(q, a)))) == orders
        assert len(orders) == d.hooks(ps)
    except d.Budget:
        stats['searches beyond the bound'] += 1
        return orders
    stats.update(new)
    stats['derivations with all choices'] += 1
    stats['classes'] += len(gs)
    stats['derivations with several classes'] += len(gs) > 1
    return orders


def single(p, orders, checks, every=False):
    """Runs of the four fixed strategies and of a random one, inside the
    whole derivation, against the calculation with the same choices."""
    stats, rng = checks.stats, checks.rng
    table = {at: d.options(c[1]) for at, _, c in d.cuts(p)}
    rows = [dict(zip(table, row)) for row in product(*table.values())]
    for order in orders:
        for choice in rows if every else [rng.choice(rows)]:
            q = p
            for place in order:
                q = d.Phase(q, place, stats).run(*choice[place])
            g = d.drawing(q)
            assert u.isomorphic(g, d.evaluate(p, choice)), 'another result'
            assert u.isomorphic(g, d.annals(q)), 'another translation'
            stats['single runs'] += 1
    q = p
    for place in rng.choice(orders):
        q = d.Phase(q, place, stats).run(rng=rng)
    assert any(u.isomorphic(d.drawing(q), g) for g in d.classes(p))
    stats['random runs'] += 1


def swap(p, checks):
    """Replace a largest cut-free part by another code for its drawing."""
    def parts(p, address=()):
        if d.free(p):
            yield address, p
        else:
            for i, q in d.premises(p):
                yield from parts(q, address+(i,))
    address, q = checks.rng.choice(list(parts(p)))
    new = play.code(d.syn.value(q), checks.rng)
    checks.stats['replaced parts'] += new != q
    assert d.same(d.classes(d.graft(p, address, new)), d.classes(p)), 'a replacement is visible'


# Parts of the suite.

def named(checks):
    for name, p in examples():
        p = label(p)
        coverage(p, checks.stats)
        orders = agree(p, checks)
        single(p, orders, checks, True)
        swap(p, checks)
        gs = d.classes(p)
        checks.say(f'{name:18}', f'cuts {len(places(p))} schedules {len(orders)} classes {len(gs)}',
                   'vertices', sorted(len(g.site) for g in gs))


def exhaustive(checks, n, part, parts):
    """Every small derivation, with every fixed strategy. Those without a
    cut stop one inference earlier."""
    for k, p in enumerate(small(n)):
        if k % parts == part and (places(p) or size(p) < n):
            coverage(p, checks.stats)
            single(p, agree(p, checks), checks, True)
            checks.stats['small derivations'] += 1


def sampled(checks, cases, part):
    for p in samples(checks, cases, 7):
        coverage(p, checks.stats)
        single(p, agree(p, checks, bound=BOUND), checks)
        swap(p, checks)
        checks.stats['random derivations'] += 1


def constants(checks, cases, part):
    """Derivations with units. Each truth axiom is read as z or not z before
    the strategy runs, and in the classes that are expected."""
    for slim in (False, True):
        for p in samples(checks, cases, 5, units=True, slim=slim):
            gs = d.classes(p)
            for g in gs:
                u.validate(g)
            agree(d.encode(p), checks, goal=[u.theta(g, d.Z) for g in gs], bound=BOUND)
            checks.stats['derivations with units'] += 1
            checks.stats['cuts on a unit'] += sum(c[1] in (T, F) for _, _, c in d.cuts(p))
            if slim:
                assert d.slim(p)
                weak = d.weak_classes(p)
                assert all(u.decide(g, full=False) for g in weak)
                ends = [u.collapse(g) for g in gs]
                assert d.same(weak, [ends[k] for k in d.kinds(ends)])
                checks.stats['derivations in LK*W'] += 1
                checks.stats['fewer classes in LK*W'] += len(weak) < len(gs)


def conversions(checks, cases, runs):
    """Three random proofs and two cuts, in both bracketings. The strategy
    runs on some of them, and the classes are compared for all."""
    maker, rng = Maker(checks.rng), checks.rng
    while cases:
        a = rng.choice(maker.pool)
        x, y = maker.prove(a, 0, 1), maker.prove(dual(a), 0, 1)
        turn, owner = rng.choice(((rotation, y), (rotation_left, x)))
        if len(judge(owner)) == 1:
            continue
        j = rng.randrange(len(judge(owner))-1)
        z = maker.prove(dual(judge(owner)[1+j]), 0, 1)
        if sum(map(weight, (x, y, z))) > 6:
            continue
        cases -= 1
        first, second = turn(x, y, z, j)
        assert judge(first) == judge(second)
        # Each bracketing has one order, and the outer cut goes last.
        (inside, outside), (other, _) = places(first)[::-1], places(second)[::-1]
        assert (inside, outside) == ((0,), ()) and other == ((1,) if turn is rotation else (0,))
        for p in (first, second) if cases < runs else ():
            agree(p, checks, bound=BOUND)
        checks.stats['conversions'] += 1
        checks.stats['conversions that change the classes'] += not d.same(
            d.classes(first), d.classes(second))


# Conversions of one cut. Every pair has the same ordered conclusion.

def turned(p, q):
    """The other premise first."""
    n, m = len(judge(p))-1, len(judge(q))-1
    return cut(p, q), ('ex', (*range(m, m+n), *range(m)), cut(q, p))


def beside(p, q, rng):
    """An exchange of the side formulas, above and below the cut."""
    s, t = (rng.sample(range(n), n) for n in (len(judge(p))-1, len(judge(q))-1))
    x, y = (('ex', (0, *(1+k for k in v)), r) for v, r in ((s, p), (t, q)))
    return cut(x, y), ('ex', (*s, *(len(s)+k for k in t)), cut(p, q))


def lost(p, q):
    """The formula of p is cut against a weakened one."""
    first, *side = judge(p)
    r = q
    for f in reversed(side):
        r = 'wk', f, r
    return cut(p, ('wk', dual(first), q)), r


def unary(p, q, rng, pool):
    """All rules with one premise on side formulas of p."""
    f, l = rng.choice(pool), judge(p)
    yield 'wk', cut(front(1, ('wk', f, p)), q), ('wk', f, cut(p, q))
    for i, j in permutations(range(1, len(l)), 2):
        yield 'par', cut(front(1, par(i, j, p)), q), par(i-1, j-1, cut(p, q))
        if i < j and l[i] == l[j]:
            yield 'ctr', cut(front(1, contract(i, j, p)), q), contract(i-1, j-1, cut(p, q))


def mixed(p, q, r):
    """A Mix with r, above and below the cut."""
    a, b, c = len(judge(p))-1, len(judge(q))-1, len(judge(r))
    order = *range(a), *range(a+b, a+b+c), *range(a, a+b)
    return cut(mix(p, r), q), ('ex', order, mix(cut(p, q), r))


def joined(p, q, r, j):
    """A tensor of a side formula of p with the head of r."""
    a, b, c = (len(judge(t))-1 for t in (p, q, r))
    order = *range(a), *range(a+b, a+b+c), *range(a, a+b)
    return (cut(front(1, tensor(front(j, p), r)), q),
            ('ex', order, tensor(front(j-1, cut(p, q)), r)))


def permuted(p, q, r):
    """Ordinary equations between cut-free proofs, for any premises."""
    a, b, c = (len(judge(t)) for t in (p, q, r))
    yield mix(p, r), ('ex', (*range(c, c+a), *range(c)), mix(r, p))
    yield mix(mix(p, q), r), mix(p, mix(q, r))
    order = *range(a), *range(a+c-1, a+b+c-1), *range(a, a+c-1)
    yield tensor(mix(p, q), r), ('ex', order, mix(tensor(p, r), q))
    for i, j in permutations(range(1, a), 2):
        yield tensor(front(1, par(i, j, p)), r), front(1, par(i, j, tensor(p, r)))


def laws(checks, cases, units=False, slim=False):
    """Random premises, also with cuts. permuted, turned, beside and lost are
    proved in Lean. The rules with one premise are a conjecture. A Mix or a
    tensor cannot pass a cut in general."""
    maker, rng, stats = Maker(checks.rng, units, slim), checks.rng, checks.stats

    def compare(name, sides, law=True):
        x, y = map(label, sides)
        assert judge(x) == judge(y)
        equal = d.same(d.classes(x), d.classes(y))
        if slim:
            assert d.slim(x) and d.slim(y)
            equal &= d.same(d.weak_classes(x), d.weak_classes(y))
        stats[name] += 1
        if law:
            assert equal, f'not an equation: {name}'
        else:
            stats[name+', other classes'] += not equal

    while cases:
        a = rng.choice([f for f in maker.pool if units or f not in (T, F)])
        p, q, r = (maker.prove(f, rng.choice((0, 0, 1)), 1)
                   for f in (a, dual(a), rng.choice([f for f in maker.pool if f != F])))
        if sum(map(weight, (p, q, r))) > 7 or len(judge(p)) > 5 or len(judge(q)) > 5:
            continue
        cases -= 1
        if any(places(label(t)) for t in (p, q, r)):
            for sides in permuted(p, q, r):
                compare('law: ordinary equation, premises with cuts', sides)
        compare('law: turn a cut', turned(p, q))
        compare('law: exchange side formulas', beside(p, q, rng))
        if all(g.fibre(0) for g in d.classes(p)):
            compare('law: cut a live formula against a weakened one', lost(p, r))
        for name, *sides in unary(p, q, rng, maker.pool):
            if name != 'ctr' or maker.allowed(judge(sides[0])[0]):
                compare(f'conjecture: {name} on side formulas', sides)
        compare('no law: Mix in a premise', mixed(p, q, r), False)
        if len(judge(p)) > 1:
            compare('no law: tensor in a premise',
                    joined(p, q, r, rng.randrange(1, len(judge(p)))), False)


# Bracketings of a tree of cuts, without the proofs.

def build(edges, order):
    """The bracketing whose cuts are made in this order."""
    pool = {v: v for e in edges.values() for v in e}
    for e in order:
        a, b = (pool[v] for v in edges[e])
        for v in pool:
            if pool[v] in (a, b):
                pool[v] = frozenset((a, b)), e
    return next(iter(pool.values()))


def inside(t):
    return {t} if isinstance(t, int) else set().union(*map(inside, t[0]))


def supported(t):
    """The orders with an inner cut before an outer one."""
    if isinstance(t, int):
        return {()}

    def shuffle(a, b):
        if not a or not b:
            yield a+b
            return
        for s in shuffle(a[1:], b):
            yield a[:1]+s
        for s in shuffle(a, b[1:]):
            yield b[:1]+s
    x, y = t[0]
    return {s+(t[1],) for a in supported(x) for b in supported(y) for s in shuffle(a, b)}


def turns(t, edges):
    """All exchanges of two adjacent cuts. The upper cut takes the side of
    the lower one that owns its port."""
    if isinstance(t, int):
        return
    for x in t[0]:
        y, = t[0]-{x}
        for z in turns(x, edges):
            yield frozenset((z, y)), t[1]
        if not isinstance(x, int):
            near, = (z for z in x[0] if inside(z) & set(edges[t[1]]))
            far, = x[0]-{near}
            yield frozenset(((frozenset((near, y)), t[1]), far)), x[1]


def orders(checks, most):
    """Every labelled tree of proofs up to this number."""
    for n in range(2, most+1):
        for code in product(range(n), repeat=n-2):
            edges = dict(enumerate(prufer(n, code)))
            groups = {}
            for order in permutations(edges):
                groups.setdefault(build(edges, order), set()).add(order)
            assert sum(map(len, groups.values())) == factorial(n-1)
            assert all(supported(t) == g for t, g in groups.items())
            # Exchanges of adjacent cuts lead to every bracketing.
            seen, todo = set(), [next(iter(groups))]
            while todo:
                t = todo.pop()
                if t not in seen:
                    seen.add(t)
                    todo += turns(t, edges)
            assert seen == groups.keys()
            checks.stats['trees of proofs'] += 1
            checks.stats['bracketings'] += len(groups)
            checks.stats['orders of cuts'] += factorial(n-1)


# Statements that are false, and objects that are refused.

def refuse(checks, name, run, message):
    try:
        run()
    except AssertionError as e:
        assert str(e) == message, (name, str(e))
        checks.stats['rejected'] += 1
        checks.say('rejected', name)
    else:
        raise AssertionError(f'accepted: {name}')


def limits(checks):
    table = {name: label(p) for name, p in examples()}
    stats = Counter()
    p = table['chain']
    refuse(checks, 'an outer cut before an inner one', lambda: d.Phase(p, (), stats),
           'the cut is not ready')
    # Two equal parts with a cut each. The result of the left one is put at
    # the right one. The conclusion is still correct.
    p = table['overlap']
    (a, c), (b, _) = d.find(p, (0,)), d.find(p, (1,))
    r = d.results(d.opening(c))[0]
    assert judge(d.graft(p, b, r)) == judge(d.graft(p, a, r)) == judge(p)
    assert places(d.graft(p, a, r)) == [(1,)] and places(d.graft(p, b, r)) == [(0,)]

    def moved():
        assert places(d.graft(p, b, r)) == [(1,)], 'another cut was removed'
    refuse(checks, 'a result at an equal part', moved, 'another cut was removed')
    # The four versus two example.
    first, second = table['first bracketing'], table['second bracketing']
    assert judge(first) == judge(second)

    def hits(g):
        return len(g.fibre(2)), len(g.fibre(5))

    a, b = ({hits(g): g for g in d.classes(p)} for p in (first, second))
    assert set(a) == {(1, 1), (1, 2), (2, 1), (2, 2)} and set(b) == {(1, 1), (2, 2)}
    assert all(u.isomorphic(a[k], a[m]) == (k == m) for k in a for m in a)
    assert all(u.isomorphic(b[k], a[k]) for k in b)
    checks.say('the four versus two example: classes', sorted(a), 'and', sorted(b))
    refuse(checks, 'an exchange of two adjacent cuts',
           lambda: assertion(d.same(a.values(), b.values()), 'the classes differ'),
           'the classes differ')
    # The second bracketing has both multiplicities at each output, but not
    # every combination of them.
    one, two = ({k[i] for k in b} for i in (0, 1))
    refuse(checks, 'separate choices for two outputs of one cut',
           lambda: assertion(set(product(one, two)) == set(b), 'the outputs are correlated'),
           'the outputs are correlated')
    # One normal form for the inner cut of the first bracketing.
    address, c = d.find(first, (0,))
    for r in d.results(d.opening(c)):
        part = d.classes(d.graft(first, address, r))
        assert len(part) == 2
        refuse(checks, 'one normal form for an inner cut',
               lambda: assertion(len(part) == len(a), 'classes are lost'), 'classes are lost')
    # Binary rules above a cut. The first pair is Mixing in the Lean module
    # LKStarDerivationLaws. The sizes are the numbers of vertices.
    for name, sides, *sizes in (
            ('a Mix moved out of a premise', mixed(ax(1), ('wk', -1, ax(3)), ax(2)), [2], [4]),
            ('a tensor moved out of a premise', joined(ax(1), grid(-1), ax(2), 1), [6, 8], [6])):
        x, y = (d.classes(label(p)) for p in sides)
        assert [sorted(len(g.site) for g in gs) for gs in (x, y)] == sizes
        checks.say(f'{name}: vertices', sizes[0], 'and', sizes[1])
        refuse(checks, name, lambda: assertion(d.same(x, y), 'the classes differ'),
               'the classes differ')
    # A later port goes blank and its cut becomes a default.
    p = table['blank port']
    _, c = d.find(p, ())
    before, = d.classes(c[2][2][2])
    after, = d.classes(c[2])
    assert before.fibre(2) and not after.fibre(0)
    g, = d.classes(p)
    assert len(g.site) == 2 and not g.fibre(0) and not g.fibre(1)


def assertion(ok, message):
    assert ok, message


JOBS = ([(named,), (limits,), (conversions, 600, 30), (orders, 5)]
        + [(exhaustive, 6, k, 6) for k in range(6)]
        + [(sampled, 60, k) for k in range(8)] + [(constants, 40, k) for k in range(4)]
        + [(laws, 250), (laws, 250), (laws, 150, True), (laws, 150, True, True)])


def job(k):
    """One independent part with its own random numbers."""
    d.forget()
    checks = Checks(SEED+k)
    run, *args = JOBS[k]
    run(checks, *args)
    return checks


def suite(workers=4):
    with ProcessPoolExecutor(workers) as pool:
        parts = list(pool.map(job, range(len(JOBS))))
    total = Checks()
    for part in parts:
        for line in part.lines:
            print(line)
        total.merge(part)
    print('Seed', SEED, 'jobs', len(JOBS))
    for k, n in sorted(total.stats.items()):
        print(f'  {k.replace("most_", "largest number of ").replace("_", " ")}: {n}')
    print('mismatches 0')
    return total


def text(p):
    """One derivation on one line. A cut shows its place."""
    op = p[0]
    if op == 'cut':
        name = ''.join(map(str, p[4])) or 'root'
        return f'CUT {name} [{show(p[1])}]({text(p[2])}, {text(p[3])})'
    if op == 'ax':
        return show(p[1])
    if op == 'ex':
        # Adjacent exchanges are shown as one, up to the last moved place.
        order = tuple(range(len(judge(p))))
        while p[0] == 'ex':
            full = p[1]+tuple(range(len(p[1]), len(order)))
            order, p = tuple(full[i] for i in order), p[2]
        n = max((i+1 for i, j in enumerate(order) if i != j), default=0)
        return f'ex[{" ".join(map(str, order[:n]))}]({text(p)})' if n else text(p)
    if op == 'wk':
        return f'wk[{show(p[1])}]({text(p[2])})'
    if op in ('par', 'ctr'):
        return f'{op}({text(p[1])})'
    return f'{op}{p[1]}({text(p[2])}, {text(p[3])})'


def trace(p):
    """All schedules of one example, with all outcomes of every phase."""
    print('conclusion', ', '.join(map(show, judge(p))))
    print('derivation', text(p))
    print('classes from the rules', sorted(len(g.site) for g in d.classes(p)), 'vertices')
    for order in d.extensions(places(p)):
        print('schedule', ' then '.join(''.join(map(str, a)) or 'root' for a in order) or 'empty')
        found = [p]
        for place in order:
            found = [q for r in found for q in d.after(r, place)]
            print('  after', ''.join(map(str, place)) or 'root')
            for q in found:
                sizes = sorted(len(g.site) for g in d.classes(q))
                print('   ', text(q), '| classes', sizes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    table = {name.replace(' ', '-'): label(p) for name, p in examples()}
    parser.add_argument('--trace', choices=table, help='print the phases of one example')
    args = parser.parse_args()
    if args.trace:
        trace(table[args.trace])
    else:
        suite()


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    main()

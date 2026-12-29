"""Ordinary LK with binary cuts, using lk_weak's occurrence identifiers.

The scheduler records contextual rewrites. No graph calculation is imported.
A packet is notation for a term, never an extra inference. Address exchange
is implicit in this identifier presentation.
"""
from dataclasses import dataclass
from itertools import count

if __package__:
    from . import lk_weak as lk
else:
    import lk_weak as lk


def cut(i, p, j, q):
    return ('cut', i, p, j, q)


def fields(p):
    return (2, 4) if p[0] == 'cut' else lk.CHILD[p[0]]


def ordinary(p):
    return p[0] not in ('mark', 'star', 'hole', 'cut') and all(
        ordinary(p[k]) for k in fields(p))


def holes(p, rule):
    return int(p[0] == rule) + sum(holes(p[k], rule) for k in fields(p))


def judge(p):
    """Return the exact addressed sequent. Recheck each rule with cuts
    in its premises using lk_weak's ordinary full typing on typed holes."""
    kind = p[0]
    assert kind not in ('star', 'hole', 'mark')
    if kind == 'cut':
        _, i, x, j, y = p
        a, b = judge(x), judge(y)
        assert lk.neg(a.pop(i)) == b.pop(j)
        assert a.keys().isdisjoint(b)
        return a | b
    shallow = p
    for k in fields(p):
        h = ('hole', k, tuple(judge(p[k]).items()))
        shallow = lk.set_child(shallow, k, h)
    return lk.conclusion(shallow, any_c=True)


def names(p):
    return tuple(lk.conclusion(p, any_c=True))


def without(p, i):
    return {k: v for k, v in lk.conclusion(p, any_c=True).items() if k != i}


def binary(p, new):
    """Expose the default branch as an actual W premise."""
    for k in lk.CHILD[p[0]]:
        p = lk.set_child(p, k, binary(p[k], new))
    if p[0] == 'or0':
        _, z, x, b, t = p
        y = new()
        return ('or2', z, x, y, ('W', y, b, t))
    if p[0] == 'or1':
        _, z, a, y, t = p
        x = new()
        return ('or2', z, x, y, ('W', x, a, t))
    return p


def last(p, z, kind):
    """Commute the specified creator to the last inference."""
    path = lk.find_creator(p, z)
    k = lk.at(p, path)
    assert k[0] == kind
    return k[:-1] + (lk.replace(p, path, k[-1]),)


def replicas(q, j, num, key):
    out = []
    for k in range(num):
        m = {a: ('copy', key, k, a) for a in set(lk.ids(q))}
        out.append((lk.rename(q, m), m[j], {a: m[a] for a in without(q, j)}))
    return out


def collect(p, groups, key, *, reverse=False):
    """Contract every bank one formula at a time. The returned address
    points through these contractions to the inner term."""
    path = ()
    if reverse:
        groups = groups[::-1]
    bank, *others = groups
    for n, nxt in enumerate(others):
        assert bank.keys() == nxt.keys()
        out = {}
        for a in bank:
            z = a if n + 1 == len(others) else ('bank', key, n, a)
            left, right = (nxt[a], bank[a]) if reverse else (bank[a], nxt[a])
            p = ('C', z, left, right, p)
            path += (4,)
            out[a] = z
        bank = out
    return p, path


@dataclass(frozen=True)
class Request:
    p: tuple
    marks: frozenset
    q: tuple
    j: object
    key: object

    def term(self):
        p, marks, q, j = self.p, self.marks, self.q, self.j
        order = [i for i in names(p) if i in marks]
        assert len(order) == len(marks)
        assert all(lk.conclusion(p)[i] == lk.neg(lk.conclusion(q)[j]) for i in marks)
        if not marks:
            return lk.wstack(without(q, j), p)
        if len(marks) == 1:
            return cut(order[0], p, j, q)
        banks = []
        for i, (t, z, d) in zip(order, replicas(q, j, len(order), ('stack', self.key))):
            p = cut(i, p, z, t)
            banks.append(d)
        return collect(p, banks, ('stack', self.key), reverse=True)[0]

    def layer(self):
        """One receiver inference, plus the subterm addresses of new tasks."""
        p, a, q, j = self.p, self.marks, self.q, self.j
        k = p[0]
        if k == 'ax':
            assert p[3][0] == 'lit' and len(a) <= 1
            if not a:
                return 'pad', self.term(), [], None
            inv = next(iter(a))
            mate = p[2] if inv == p[1] else p[1]
            return 'identity', lk.rename(q, {j: mate}), [], None
        if k in ('C', 'or2', 'W'):
            split = p[1] in a
            assert not split or k == 'C'
            m = (a - {p[1]}) | set(lk.inputs(p)) if split else a
            child = Request(p[-1], m, q, j, (self.key, 0))
            if split:
                return 'split', child.term(), [((), child)], None
            return k, p[:-1] + (child.term(),), [((len(p) - 1,), child)], None
        assert k in ('and', 'mix')
        fire = k == 'and' and p[1] in a
        copies = replicas(q, j, 3 if fire else 2, self.key)
        children, jobs = [], []
        for n, pos in enumerate(fields(p)):
            t, i, _ = copies[n]
            sub = p[pos]
            marks = a.intersection(names(sub))
            child = Request(sub, marks, t, i, (self.key, n))
            children.append(child)
            jobs.append(((pos,), child))
        target = p
        for pos, child in zip(fields(p), children):
            target = lk.set_child(target, pos, child.term())
        if fire:
            t, i, _ = copies[2]
            target = cut(p[1], target, i, t)
        rhs, context = collect(target, [d for _, _, d in copies], self.key)
        inside = context + ((2,) if fire else ())
        return ('focus' if fire else k), rhs, [(inside + x, t) for x, t in jobs], (
            context if fire else None)


def principal(p, reverse):
    _, x, left, y, right = p
    assert left[0] == 'and' and right[0] == 'or2' and left[1] == x and right[1] == y
    assert ordinary(left) and ordinary(right)
    pairs = [(left[2], left[3], right[2]), (left[4], left[5], right[3])]
    (i, s, k), (j, t, l) = pairs[::-1] if reverse else pairs
    return cut(j, t, l, cut(i, s, k, right[4]))


def drop(p, side):
    _, i, a, j, b = p
    if side:
        a, i, b, j = b, j, a, i
    assert a[0] == 'W' and a[1] == i and ordinary(a) and ordinary(b)
    return lk.wstack(without(b, j), a[3])


@dataclass(frozen=True)
class Rewrite:
    path: tuple
    rule: str
    before: tuple
    after: tuple
    request: Request | None = None

    @property
    def directed(self):
        if self.request:
            return bool(self.request.marks)
        return self.rule in ('first', 'second', 'dropL', 'dropR')


class Planner:
    """Reduce one edge at a time under the surrounding pending cuts."""
    def __init__(self, tree, *, sink_mix=True):
        self.start = self.tree = tree
        self.sink_mix = sink_mix
        self.events = []
        self.completed = []
        self.serial = count()
        self.new = lk.Fresh('ordinary')

    def put(self, path, rule, after, request=None):
        before = lk.at(self.tree, path)
        if before == after and (not request or not request.marks):
            return
        self.events.append(Rewrite(path, rule, before, after, request))
        self.tree = lk.replace(self.tree, path, after)

    def expose(self, path):
        d = lk.at(self.tree, path)
        assert ordinary(d)
        # Spell out E and D in this order. Individual E expansions,
        # garbage collection, and exposing defaults are separate equations.
        while True:
            hit = next(((p, x) for p, x in lk.positions(d)
                        if x[0] == 'ax' and x[3][0] != 'lit'), None)
            if hit is None:
                break
            focus, ax = hit
            self.put(path + focus, 'eta', lk.eta_step(ax, self.new))
            d = lk.at(self.tree, path)
        d, _ = lk.normalise(d, self.new)
        self.put(path, 'factor', d)
        d = lk.gc(d)
        self.put(path, 'excise', d)
        d = binary(d, self.new)
        self.put(path, 'default', d)
        return d

    def send(self, path, req):
        assert lk.at(self.tree, path) == req.term()
        name, result, tasks, focus = req.layer()
        self.put(path, name, result, req)
        for sub, child in tasks:
            self.send(path + sub, child)
        if focus is not None:
            loc = path + focus
            _, _, _, j, q = lk.at(self.tree, loc)
            self.put(loc + (4,), 'open', last(q, j, 'or2'))
            redex = lk.at(self.tree, loc)
            self.put(loc, 'second' if self.reverse else 'first', principal(redex, self.reverse))
            self.reduce(loc + (4,))
            self.reduce(loc)

    def reduce(self, path=()):
        start = len(self.events)
        original = lk.at(self.tree, path)
        _, i, left, j, right = original
        assert original[0] == 'cut' and ordinary(left) and ordinary(right)
        p = self.expose(path + (2,))
        q = self.expose(path + (4,))
        A = lk.conclusion(p)[i]
        dead_l, dead_r = i in lk.dead(p), j in lk.dead(q)
        if dead_l or dead_r:
            side = not dead_l or (dead_r and not self.copy)
            self.put(path + ((4,) if side else (2,)), 'weaken',
                     last(q, j, 'W') if side else last(p, i, 'W'))
            self.put(path, 'dropR' if side else 'dropL', drop(lk.at(self.tree, path), side))
        else:
            if A[0] == 'or' or (A[0] == 'lit' and not self.copy):
                p, i, q, j = q, j, p, i
                self.put(path, 'turn', cut(i, p, j, q))
            # Two permitted factorizations of a tensor with an independent
            # pair. The default puts the free component in the right premise.
            if self.sink_mix and p[0] == 'mix' and p[1][0] == 'and' and p[1][1] == i:
                left = p[1]
                p = left[:-1] + (('mix', left[-1], p[2]),)
                self.put(path + (2,), 'permute', p)
            self.send(path, Request(p, frozenset([i]), q, j, next(self.serial)))
        result = lk.at(self.tree, path)
        assert ordinary(result)
        self.completed.append((original, result, start, len(self.events), self.copy, self.reverse))

    def phase(self, path, copy, reverse):
        self.copy, self.reverse = copy, reverse
        self.reduce(path)
        return lk.at(self.tree, path)

"""Derivations with cuts at any place, for G8g. See docs/classical/propositional/cut-steps-and-derivations.md.

A derivation is a code of stepwise_cut, or ('one',) for the truth axiom. A
cut is ('cut', f, p, q, place). Its place lists the premises taken at the
binary rules between the root and the cut, 0 for the left one. Three
readings are kept apart.

  Phase, results   run the list strategy of G8e at a ready cut
  classes          evaluates the rules of the derivation on graphs
  annals           translates a cut-free derivation by lk_weak

classes never looks at a run, and the runs never look at classes.
"""
from functools import lru_cache
from itertools import count, permutations, product
from math import factorial, prod

if __package__:
    from . import check_g7e as rule, compound_cut as free_cut, elementary_cut as links
    from . import stepwise_cut as syn, stepwise_play as play, unit_cut as u
    from .check_g8e import formula, translate
    from .unit_cut import T, dual, literal
else:
    import check_g7e as rule
    import compound_cut as free_cut
    import elementary_cut as links
    import stepwise_cut as syn
    import stepwise_play as play
    import unit_cut as u
    from check_g8e import formula, translate
    from unit_cut import T, dual, literal


BINARY = 'tensor', 'mix', 'cut'
AXIOMS = 'ax', 'one'


# Syntax.

@lru_cache(maxsize=None)
def judge(p):
    """The exact ordered conclusion."""
    op = p[0]
    if op == 'one':
        return (T,)
    if op == 'ax':
        assert literal(p[1]) and p[1] > 0
        return p[1], -p[1]
    if op in BINARY:
        l, m = judge(p[2]), judge(p[3])
        if op == 'cut':
            assert l[0] == p[1] and m[0] == dual(p[1]), 'the premises do not match the cut'
            return l[1:]+m[1:]
        if op == 'mix':
            assert len(l) == p[1]
            return l+m
        assert len(l) == p[1]+1
        return (('&', l[0], m[0]),)+l[1:]+m[1:]
    l = judge(p[-1])
    if op == 'ex':
        assert sorted(p[1]) == list(range(len(p[1]))) and len(p[1]) <= len(l)
        return syn.act(p[1], l)
    if op == 'wk':
        return (p[1],)+l
    if op == 'par':
        return (('|', l[0], l[1]),)+l[2:]
    assert op == 'ctr' and l[0] == l[1]
    return l[1:]


def premises(p):
    return () if p[0] in AXIOMS else syn.premises(p)


@lru_cache(maxsize=None)
def free(p):
    return p[0] != 'cut' and all(free(q) for _, q in premises(p))


def label(p, at=()):
    """Write its place at every cut."""
    if p[0] in AXIOMS:
        return p
    if p[0] in BINARY:
        q = p[0], p[1], label(p[2], at+(0,)), label(p[3], at+(1,))
        return q+(at,) if p[0] == 'cut' else q
    return p[:-1]+(label(p[-1], at),)


def cuts(p, at=(), address=()):
    """Every cut with its present place and its full address."""
    if p[0] == 'cut':
        yield at, address, p
    for i, q in premises(p):
        yield from cuts(q, at+(i-2,) if p[0] in BINARY else at, address+(i,))


def places(p):
    """The places of the cuts. Each cut still carries its first name."""
    found = [at for at, _, _ in cuts(p)]
    assert all(at == c[4] for at, _, c in cuts(p)), 'a cut has another name'
    assert len(set(found)) == len(found)
    return found


def ready(p):
    """The cuts whose two premises are free of cuts."""
    return [at for at, _, c in cuts(p) if free(c[2]) and free(c[3])]


def find(p, place):
    (address, c), = ((a, c) for at, a, c in cuts(p) if at == place)
    return address, c


def graft(p, address, r):
    """Put r at an address and keep everything else."""
    if not address:
        return r
    i = address[0]
    return p[:i]+(graft(p[i], address[1:], r),)+p[i+1:]


# Schedules.

def inner(a, b):
    """The cut b stands in a premise of the cut a."""
    return a != b and b[:len(a)] == a


def extensions(ps):
    """All orders of the places in which an inner cut comes first."""
    return [s for s in permutations(ps)
            if not any(inner(a, b) for i, a in enumerate(s) for b in s[i+1:])]


def hooks(ps):
    """The number of these orders by the hook formula for forests."""
    return factorial(len(ps)) // prod(1+sum(inner(a, b) for b in ps) for a in ps)


def schedules(p, erase):
    """All orders in which ready cuts can be removed. erase(p, place) is any
    derivation after the phase at this place."""
    found = ready(p)
    if not found:
        assert free(p), 'cuts are left and none is ready'
        return [()]
    return [(a, *s) for a in found for s in schedules(erase(p, a), erase)]


# Runs of the strategy.

class Local:
    """The strategy at one cut. Every present expression is judged."""
    context = False

    def __init__(self, c):
        self.c, self.goal = c, syn.judge(syn.erase(c), True)

    def code(self, xs, rng, head=False):
        return play.code(xs, rng, self.context, head)

    def last(self, w, name, arg, rng):
        return play.last(w, name, arg, rng, self.context)

    def forward(self, path, move, arg=None):
        name, new = syn.go(links.walk(self.c, path), move, arg)
        self.c = links.replace(self.c, path, new)
        self.check(name)

    def check(self, name):
        assert syn.judge(syn.erase(self.c), True) == self.goal


def opening(c):
    """The first state for a cut with free premises."""
    _, f, p, q, _ = c
    assert free(p) and free(q), 'the cut is not ready'
    return syn.State('cut', (f, judge(p)[1:], judge(q)[1:], p, q))


class Phase(Local):
    """One phase inside a derivation. After every step the whole expression
    is judged. At the end the other cuts are found at their old places."""

    def __init__(self, whole, place, stats):
        self.address, c = find(whole, place)
        super().__init__(opening(c))
        self.whole, self.place, self.end, self.stats = whole, place, judge(whole), stats
        self.names = sorted(places(whole))
        self.work = 1
        self.present()

    def present(self):
        term = syn.erase(self.c)
        assert judge(graft(self.whole, self.address, term)) == self.end
        own = sum(1 for _ in cuts(term))
        self.stats['intermediate judgments'] += 1
        self.stats['steps with more cuts'] += own > self.work
        self.stats['most_cuts at once'] = max(self.stats['most_cuts at once'], own)
        self.work = own

    def check(self, name):
        super().check(name)
        self.stats['steps'] += 1
        self.stats['directed steps'] += bool(play.flag(name))
        self.present()

    def run(self, copy=1, reverse=False, rng=None, limit=4096):
        """Four fixed strategies, or random moves with a generator."""
        for _ in range(limit):
            if self.c.op == 'done':
                break
            if rng:
                play.expand(self, *rng.choice(list(play.strategy_moves(self.c, (), rng))), rng)
                continue
            path, move = play.scripted(self, copy, reverse)
            if move == 'cross':
                self.forward(path, move)
            else:
                play.expand(self, path, move)
        out = graft(self.whole, self.address, self.c.data[0])
        assert free(self.c.data[0]) and judge(out) == self.end
        # Exactly this cut is gone. The other ones keep their names.
        assert sorted(places(out)+[self.place]) == self.names, 'another cut was removed'
        self.stats['phases'] += 1
        return out


class Budget(Exception):
    """An exhaustive search met more new states than allowed."""


SEEN = {}
WORK = [0, None]


def budget(n=None):
    """Allow this number of new states from now on, or any number."""
    WORK[:] = 0, n


def forget():
    """Start again without stored results, so that a job is reproducible."""
    budget()
    SEEN.clear()
    for f in (judge, free, canon, outcomes, drawing, classes, weak_classes):
        f.cache_clear()


@lru_cache(maxsize=None)
def canon(p):
    """One code for every drawing, namely the first one that was met."""
    g = drawing(p)
    s = u.signature(g)
    block = SEEN.setdefault(s[2], [])
    for q, h, t in block:
        if u.bijection(g, s, h, t):
            return q
    block.append((p, g, s))
    return p


CODES = {'done': (0,), 'cut': (3, 4), 'send': (2, 4), 'fire': (4,), 'wait': (5,)}


def tidy(c):
    """The same state with these codes. The strategy reads drawings only."""
    d = tuple(canon(x) if i in CODES.get(c.op, ()) else x for i, x in enumerate(c.data))
    return c._replace(data=d, children=tuple(map(tidy, c.children)))


def sorted_tuple(xs):
    return tuple(sorted(xs))


def arrange(w):
    """An order of marked cells that does not depend on their present order,
    except for cells that a few rounds of refinement cannot tell apart."""
    def ranks(keys):
        order = {k: i for i, k in enumerate(sorted(set(keys.values())))}
        return {v: order[k] for v, k in keys.items()}

    about = ranks({v: (str(x.f), m, s) for x, m in w for v, s in x.sites})
    near = {v: [t for e in x.edges if v in e for t in e if t != v] for x, _ in w for v in x.ends}
    for _ in range(3):
        about = ranks({v: (k, about[-v], sorted_tuple(about[t] for t in near[v]))
                       for v, k in about.items()})
    return tuple(sorted(range(len(w)), key=lambda i: (
        str(w[i][0].f), w[i][1], sorted(about[v] for v in w[i][0].ends))))


def results(c):
    """All runs of the strategy from a state, with one code per drawing."""
    if c.op == 'send':
        # An exchange is always allowed first. It puts equal packets together.
        w = tuple(zip(syn.value(c.data[4]), (m for _, m in c.data[3]), strict=True))
        order = arrange(w)
        if order != tuple(range(len(w))):
            step = Local(c)
            p = play.read(tuple(w[i] for i in order))
            step.forward((), 'expose', (4, ('ex', syn.inverse(order), p)))
            step.forward((), 'cross')
            c = step.c
    return outcomes(tidy(c))


@lru_cache(maxsize=None)
def outcomes(c):
    if c.op == 'done':
        return c.data
    WORK[0] += 1
    if WORK[1] is not None and WORK[0] > WORK[1]:
        raise Budget
    found = {}
    if any(x.op != 'done' for x in c.children):
        # The parts of a frame run separately.
        for picks in product(*map(results, c.children)):
            found.update(dict.fromkeys(results(c._replace(children=tuple(map(syn.done, picks))))))
    else:
        for path, move in play.strategy_moves(c):
            step = Local(c)
            play.expand(step, path, move)
            found.update(dict.fromkeys(results(step.c)))
    return tuple(found)


def after(p, place):
    """The derivations after all runs of one phase, one per drawing."""
    address, c = find(p, place)
    names = set(places(p))
    for r in results(opening(c)):
        out = graft(p, address, r)
        assert judge(out) == judge(p) and set(places(out)) == names-{place}
        yield out


# Graphs.

def kinds(graphs):
    """The first index of every class over the fixed target."""
    found, first = {}, []
    for k, g in enumerate(graphs):
        s = u.signature(g)
        block = found.setdefault(s[2], [])
        if not any(u.bijection(g, s, h, t) for h, t in block):
            block.append((g, s))
            first.append(k)
    return first


@lru_cache(maxsize=8192)
def drawing(p):
    """The drawing of a cut-free code in the lists of G8f, as a graph."""
    return links.proof(syn.value(p))


def constructor(p, parts):
    """One rule other than cut on graphs over the exact premises."""
    op = p[0]
    if op == 'one':
        return rule.truth()
    if op == 'ax':
        return rule.axiom(p[1])
    if op == 'mix':
        return u.disjoint(*parts)
    if op == 'tensor':
        return rule.tensor(parts[0], 0, parts[1], 0)
    g, = parts
    if op == 'ex':
        order = syn.inverse(p[1])+tuple(range(len(p[1]), len(g.seq)))
        return u.route(g, syn.act(p[1], g.seq), [(i,) for i in order])
    if op == 'wk':
        return rule.weaken(g, p[1])
    return rule.disjoin(g, 0, 1) if op == 'par' else rule.contract(g, 0, 1)


@lru_cache(maxsize=None)
def classes(p):
    """The graph evaluation, by recursion on the original rules. The premises
    of a rule are evaluated once, and a cut is the calculation of G8b on two
    of these values. There is one graph for every class."""
    found = []
    for parts in product(*(classes(q) for _, q in premises(p))):
        found += (u.outcomes(parts[0], 0, parts[1], 0) if p[0] == 'cut'
                  else [constructor(p, parts)])
    assert found and all(g.seq == judge(p) for g in found)
    return tuple(found[k] for k in kinds(found))


def evaluate(p, choice, eliminate=free_cut.eliminate):
    """The same evaluation with one fixed calculation at every cut."""
    if p[0] != 'cut':
        return constructor(p, [evaluate(q, choice, eliminate) for _, q in premises(p)])
    copy, reverse = choice[p[4]]
    x, y = (evaluate(q, choice, eliminate) for q in p[2:4])
    return eliminate(x, 0, y, 0, copy=copy, reverse=reverse)


def options(f):
    """The fixed strategies that can differ at this cut formula."""
    return [(c, r) for c in (0, 1) for r in (False, True) if not (literal(f) and r)]


def same(gs, hs):
    """The two lists have the same classes."""
    return rule.same_classes(list(gs), list(hs))


# The third reading, for cut-free derivations without units.

def annals(p):
    new = count()

    def go(p):
        op = p[0]
        if op == 'ax':
            i, j = next(new), next(new)
            return ('ax', i, j, formula(p[1])), (i, j)
        if op in ('mix', 'tensor'):
            (a, l), (b, m) = go(p[2]), go(p[3])
            if op == 'mix':
                return ('mix', a, b), l+m
            z = next(new)
            return ('and', z, l[0], a, m[0], b), (z,)+l[1:]+m[1:]
        a, l = go(p[-1])
        if op == 'ex':
            return a, syn.act(p[1], l)
        z = next(new)
        if op == 'wk':
            return ('W', z, formula(p[1]), a), (z,)+l
        return ('or2' if op == 'par' else 'C', z, l[0], l[1], a), (z,)+l[2:]

    return translate(*go(p))


# Units. The truth constant is read as z or not z, on both sides.

Z = 99


def encode(p):
    """A derivation without units. A cut on a unit has one blank side again."""
    op = p[0]
    if op == 'one':
        return 'par', ('ax', Z)
    if op == 'ax':
        return p
    if op == 'cut':
        return op, u.encode(p[1], Z), encode(p[2]), encode(p[3]), p[4]
    if op in BINARY:
        return op, p[1], encode(p[2]), encode(p[3])
    return (op, u.encode(p[1], Z), encode(p[2])) if op == 'wk' else p[:-1]+(encode(p[-1]),)


@lru_cache(maxsize=None)
def weak_classes(p):
    """The evaluation for LK*W. Equal truth axioms are merged after a cut."""
    found = []
    for parts in product(*(weak_classes(q) for _, q in premises(p))):
        found += (map(u.collapse, u.outcomes(parts[0], 0, parts[1], 0)) if p[0] == 'cut'
                  else [constructor(p, parts)])
    return tuple(found[k] for k in kinds(found))


def slim(p):
    """A derivation of LK*W. Only literals and conjunctions are contracted."""
    f = judge(p)[0]
    return (p[0] != 'ctr' or literal(f) or f[0] == '&') and all(slim(q) for _, q in premises(p))


# Writing derivations.

def front(i, p):
    """Bring one occurrence to the head."""
    return ('ex', (i, *range(i)), p) if i else p


def tensor(p, q):
    return 'tensor', len(judge(p))-1, p, q


def mix(p, q):
    return 'mix', len(judge(p)), p, q


def cut(p, q):
    return 'cut', judge(p)[0], p, q, None


def sort(p, target):
    """The exchange that gives the conclusion this order. Equal formulas keep
    their order."""
    left, order = list(enumerate(judge(p))), []
    for f in target:
        k = next(k for k, (_, g) in enumerate(left) if g == f)
        order.append(left.pop(k)[0])
    assert not left
    return p if order == sorted(order) else ('ex', tuple(order), p)

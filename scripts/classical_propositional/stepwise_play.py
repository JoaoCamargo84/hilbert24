"""Aligned players for G8f. One side moves, the other answers.

Pair plays a compound edge, Wires a literal edge and Stage a cut tree.
An answer is built from the present row or from the present code. After
every move the relation of stepwise_cut is checked again from scratch.
"""
from collections import Counter
from itertools import product
from math import prod
import random

if __package__:
    from . import stepwise_cut as syn
    from .elementary_cut import (Redex, advance, choose, ctx, ends, forced, opening, readout,
                                 replace, select_send, slots, walk)
    from .elementary_check import check_edge, check_finish, check_start
    from .stepwise_cut import State, Trail
else:
    import stepwise_cut as syn
    from elementary_cut import (Redex, advance, choose, ctx, ends, forced, opening, readout,
                                replace, select_send, slots, walk)
    from elementary_check import check_edge, check_finish, check_start
    from stepwise_cut import State, Trail


SEED = 807
SILENT = ('silent',)
QUIET = {'join', 'brokenL', 'brokenR', 'delete', 'clear', 'dropL', 'dropR', 'weave', 'again',
         'nil', 'merge', 'push'}
CLOSES = {'swap': 'turn', 'returnRoute': 'ex', 'returnPad': 'wk', 'returnPar': 'par',
          'returnAdd': 'ctr', 'combine': 'mix', 'rebuild': 'tensor', 'seal': 'pair'}
CROSSES = {'route': 'ex', 'pad': 'wk', 'par': 'par', 'add': 'ctr', 'mix': 'mix',
           'tensor': 'tensor'}


class Checks:
    """Counters. A viewer sees each related pair after its move."""

    def __init__(self, seed=SEED, viewer=None):
        self.stats, self.quiet, self.equations = Counter(), Counter(), Counter()
        self.clauses, self.moves, self.beats = Counter(), Counter(), Counter()
        self.lines = []
        self.rng = random.Random(seed)
        self.viewer = viewer

    def say(self, *words):
        self.lines.append(' '.join(map(str, words)))

    def merge(self, other):
        for name in ('quiet', 'equations', 'clauses', 'moves', 'beats'):
            getattr(self, name).update(getattr(other, name))
        for k, n in other.stats.items():
            top = isinstance(k, str) and k.startswith(('most_', 'max_'))
            self.stats[k] = max(self.stats[k], n) if top else self.stats[k]+n


# Moves of a row. The same list is used for a packet of the graph and,
# with the drawing of its receiver, for a packet of the syntax.

def blocks(w, skip=()):
    """Slots that are linked by a wire, apart from the skipped ones."""
    left = [i for i in range(len(w)) if i not in skip]
    while left:
        part = [left.pop(0)]
        while True:
            bank = {-u for i in part for u in w[i][0].ends}
            more = [i for i in left if w[i][0].ends & bank]
            if not more:
                break
            part += more
            left = [i for i in left if i not in more]
        yield tuple(sorted(part))


def picks(options, rng):
    """Every choice of one option each, or a sample if there are many."""
    if rng and prod(map(len, options)) > 16:
        return [tuple(map(rng.choice, options)) for _ in range(4)]
    return product(*options)


def halves(x, rng=None):
    parts = tuple(x.components())
    for pick in picks([(0, 1)]*len(parts), rng):
        if 0 < sum(pick) < len(parts):
            yield frozenset(u for c, k in zip(parts, pick) if k for u in c)


def menu(w, rng=None):
    """Each rule that can be read from the row after one exchange. Rules
    that add a blank copy or a blank part are left to the Lean proofs."""
    n = len(w)
    for i, (x, m) in enumerate(w):
        first = (i,)+tuple(j for j in range(n) if j != i)
        if not x.sites:
            if not m:
                yield first, 'pad', None
            continue
        if not isinstance(x.f, int) and x.f[0] == '|':
            if not m:
                yield first, 'par', None
        for part in halves(x, rng):
            yield first, 'split' if m else 'add', part
        if not isinstance(x.f, int) and x.f[0] == '&' and len(tuple(x.components())) == 1:
            groups = list(blocks(w, (i,)))
            a, b = x.child(0).ends, x.child(1).ends
            sides = []
            for g in groups:
                bank = {-u for j in g for u in w[j][0].ends}
                sides.append([k for k, e in ((0, b), (1, a)) if not bank & e])
            for pick in picks(sides, rng):
                l = [j for g, k in zip(groups, pick) if not k for j in g]
                r = [j for g, k in zip(groups, pick) if k for j in g]
                yield (i, *sorted(l), *sorted(r)), 'fire' if m else 'tensor', len(l)
    groups = list(blocks(w))
    for pick in picks([(0, 1)]*len(groups), rng):
        l, r = ([j for g, k in zip(groups, pick) if k == s for j in g] for s in (0, 1))
        if all(any(w[j][0].sites for j in side) for side in (l, r)):
            yield (*sorted(l), *sorted(r)), 'mix', len(l)
    if n == 2 and all(isinstance(x.f, int) and len(x.sites) == 1 for x, _ in w):
        order = (0, 1) if w[0][0].f > 0 else (1, 0)
        marks = tuple(w[i][1] for i in order)
        names = {(False, False): 'ax', (True, False): 'plugL', (False, True): 'plugR'}
        yield order, names[marks], None


def marked(xs, head=False):
    """A row for the reader. The head can be marked as the cut formula."""
    m = head and bool(xs[0].sites) and syn.face(xs[0].f)
    return tuple((x, m and not i) for i, x in enumerate(xs))


def read(w, rng=None, context=False):
    """A clean code for a row, by reading one rule at a time. With the
    last flag a tensor of the context is read before a marked one."""
    if rng:
        order, name, arg = rng.choice(list(menu(w, rng)))
        p = last(tuple(w[i] for i in order), name, arg, rng, context)
        return p if order == tuple(range(len(w))) else ('ex', syn.inverse(order), p)
    name, arg = select_send(w, context)
    if name == 'route':
        return 'ex', syn.inverse(arg), read(tuple(w[i] for i in arg), None, context)
    return last(w, name, arg, None, context)


def last(w, name, arg, rng=None, context=False):
    """A code for the row whose last inference is the given rule."""
    (x, m), tail = w[0], w[1:]

    def sub(u):
        return read(u, rng, context)

    if name in ('ax', 'plugL', 'plugR'):
        return 'ax', x.f
    if name == 'pad':
        return 'wk', x.f, sub(tail)
    if name == 'par':
        return 'par', sub(((x.child(0), False), (x.child(1), False))+tail)
    if name in ('add', 'split'):
        return 'ctr', sub(((x.restrict(arg), m), (x.restrict(x.ends-arg), m))+tail)
    if name == 'mix':
        return 'mix', arg, sub(w[:arg]), sub(w[arg:])
    assert name in ('tensor', 'fire')
    return ('tensor', arg, sub(((x.child(0), False),)+tail[:arg]),
            sub(((x.child(1), False),)+tail[arg:]))


def code(xs, rng=None, context=False, head=False):
    return read(marked(xs, head), rng, context)


def event_name(a, ev):
    """The name of a graph move, read from the link that is changed."""
    rule = ev.rule
    if rule in QUIET:
        return SILENT
    if rule in ('eraseL', 'eraseR'):
        return ('drop',)
    if rule in ('left', 'right'):
        return ('take', rule == 'left')
    if rule in ('plugL', 'plugR'):
        return ('plug',)
    if rule == 'split':
        return ('split',)
    if rule == 'fire':
        return ('meet',)
    if rule in ('firstL', 'firstR'):
        return ('main', rule == 'firstR')
    if rule == 'second':
        return ('resume',)
    if rule in CLOSES:
        return ('close', CLOSES[rule])
    if rule == 'ax':
        return ('cross', 'ax', False)
    return ('cross', CROSSES[rule], syn.busy(syn.pattern(walk(a, ev.path).data[3])))


def flag(name):
    """The direction flag of G8e."""
    return name[0] in ('drop', 'split', 'plug', 'meet', 'main') or name[0] == 'cross' and name[2]


def wires(bank):
    return set(map(abs, ends(bank)))


def debt(a):
    """The bound of the Lean proof for the silent moves that are left."""
    op, d, ch = a
    n = sum(map(debt, ch))
    if op == 'zip':
        return 3*len(d[1])+1
    if op == 'joint':
        return len(wires(d[0]))+len(wires(d[1]))+3
    if op == 'loss':
        return len(wires(d[0])-d[1])+1
    if op in ('again', 'weave'):
        return n+3*len(d[-1])+2
    return n+int(op in ('push', 'dropL', 'dropR'))


class Player:
    """What the two kinds of phases share. c is the state and a the box."""
    literal = False

    def __init__(self, p, q, l, r, checks, context=False):
        assert ctx(l)[0] == syn.dual(ctx(r)[0])
        self.context = context
        self.l, self.r = l, r
        self.u, self.v = syn.look(l[1:]), syn.look(r[1:])
        self.c = State('cut', (l[0].f, ctx(l[1:]), ctx(r[1:]), p, q))
        self.goal = ctx(l[1:]+r[1:])
        self.checks = checks
        self.expected = 1
        self.syntax, self.graph = [], []

    def code(self, xs, rng, head=False):
        return code(xs, rng, self.context, head)

    def last(self, w, name, arg, rng):
        return last(w, name, arg, rng, self.context)

    def copy(self):
        """Another player at the same pair. All data are immutable."""
        new = object.__new__(type(self))
        new.__dict__.update(self.__dict__)
        new.syntax, new.graph = list(self.syntax), list(self.graph)
        return new

    def verify(self, note=None):
        log = self.relate()
        self.term = syn.erase(self.c)
        assert syn.judge(self.term, True) == self.goal
        self.owned = syn.claims(self.c, self.term, log)
        # Only the named moves change the number of actual cuts.
        assert len(self.owned) == self.expected
        self.log = [x for x in log if isinstance(x[1], str)]
        stats = self.checks.stats
        stats['relations'] += 1
        stats['cut_owners'] += len(self.owned)
        stats['most_cuts'] = max(stats['most_cuts'], len(self.owned))
        marks = Counter(frame for (frame, i), *_ in self.owned if i is not None)
        stats['most_marks'] = max(stats['most_marks'], *marks.values(), 0)
        for _, op, target in self.log:
            self.checks.clauses[op, target] += 1
        if self.a is not None:
            c, a = self.returned()
            stats['syntax_returned_first'] += int(c and not a)
            stats['graph_returned_first'] += int(a and not c)
        if self.checks.viewer:
            self.checks.viewer(self, note)

    def play(self, path, rule, arg=None):
        """One move of the syntax."""
        name, new = syn.go(walk(self.c, path), rule, arg)
        self.c = replace(self.c, path, new)
        self.expected += {('split',): 1, ('plug',): -1, ('drop',): -1, ('main', False): 1,
                          ('main', True): 1}.get(name, 0)
        self.syntax.append(name)
        self.checks.moves[name] += 1
        return name

    def heard(self, names):
        """What the other side can see."""
        if self.literal:
            return [n for n in names if n[0] in ('take', 'drop', 'plug')]
        return [n for n in names if n != SILENT]

    def compare(self):
        """The two runs have the same visible names and did real work."""
        assert self.heard(self.syntax) == self.heard(self.graph)
        assert any(map(flag, self.syntax)) and any(map(flag, self.graph))
        self.checks.stats['phases'] += 1

    def draw(self, ev):
        """One move of the graph."""
        name = event_name(self.a, ev)
        b = advance(self.a, ev)
        check_edge(self.a, ev, b, self.checks.stats)
        assert syn.lively(b)
        self.a = b
        self.graph.append(name)
        self.checks.beats[ev.rule] += 1
        return name


class Pair(Player):
    """A phase of a compound edge."""

    def __init__(self, p, q, l, r, checks, context=False):
        super().__init__(p, q, l, r, checks, context)
        self.a = opening(l, r, 'chart')
        check_start(l, r, Redex((), 'chart'), self.a)
        self.verify('open')

    def relate(self):
        return syn.match(self.c, self.a, self.u, self.v)

    def settle(self, path):
        """Finish the bookkeeping of one panel, silently."""
        bound = debt(walk(self.a, path))
        n = 0
        while (sub := walk(self.a, path)).op != 'val':
            ev = choose(sub, 0, False)
            assert self.draw(ev._replace(path=path+ev.path)) == SILENT
            n += 1
            assert debt(walk(self.a, path)) <= bound-n
        return n

    # The syntax moves first.

    def forward(self, path, rule, arg=None):
        c = walk(self.c, path)
        a = walk(self.a, path)
        ev = None
        if rule in ('dropL', 'dropR'):
            ev = Redex(path, 'erase'+rule[-1])
        elif rule in ('left', 'right'):
            ev = Redex(path, rule)
        elif rule == 'cross':
            p, w = c.data[4], c.data[3]
            bank = tuple(x for x, _ in a.data[3])
            kind = p[0]
            m = w[0][1]
            if kind == 'ax':
                ev = Redex(path, 'plugL' if m else 'plugR' if w[1][1] else 'ax')
            elif kind == 'ex':
                full = p[1]+tuple(range(len(p[1]), len(w)))
                ev = Redex(path, 'route', syn.inverse(full))
            elif kind == 'ctr':
                x = syn.unfold(p, bank)[0][0]
                ev = Redex(path, 'split' if m else 'add', x.ends)
            elif kind in ('mix', 'tensor'):
                ev = Redex(path, 'fire' if kind == 'tensor' and m else kind, p[1])
            else:
                ev = Redex(path, {'wk': 'pad', 'par': 'par'}[kind])
        elif rule != 'expose':
            quiet = sum(self.settle(path+(i,)) for i in range(len(c.children)))
            self.checks.quiet[quiet] += 1
            names = {'first': 'firstL', 'second': 'firstR', 'resume': 'second'}
            back = {v: k for k, v in CLOSES.items()}
            key = 'pair' if c.op == 'seal' else c.op
            ev = Redex(path, names.get(rule) or back[key])
        name = self.play(path, rule, arg)
        if ev is None:
            assert name == SILENT
            self.checks.stats['idle_graph'] += 1
        else:
            assert self.draw(ev) == name
        self.verify(name)

    # The graph moves first.

    def reflect(self, ev, rng=None):
        path, rule, arg = ev
        a = walk(self.a, path)
        name = event_name(self.a, ev)
        todo = []
        if rule in ('eraseL', 'eraseR', 'left', 'right'):
            _, l, r = a.data
            if rule == 'eraseL':
                todo = [('expose', (3, ('wk', l[0].f, self.code(l[1:], rng)))), ('dropL', None)]
            elif rule == 'eraseR':
                todo = [('expose', (4, ('wk', r[0].f, self.code(r[1:], rng)))), ('dropR', None)]
            else:
                todo = [('expose', (3, self.code(l, rng, True))),
                        ('expose', (4, self.code(r, rng, True))), (rule, None)]
        elif a.op == 'send':
            w = a.data[3]
            if rule == 'route':
                p = 'ex', syn.inverse(arg), read(tuple(w[i] for i in arg), rng, self.context)
            else:
                p = self.last(w, rule, arg, rng)
            todo = [('expose', (4, p)), ('cross', None)]
        elif rule in ('firstL', 'firstR'):
            z = a.data[1]
            s = 'par', self.code((z[0].child(0), z[0].child(1))+z[1:], rng)
            todo = [('expose', (4, s)), ('first' if rule == 'firstL' else 'second', None)]
        elif rule == 'second':
            todo = [('resume', None)]
        elif name != SILENT:
            todo = [('close', None)]
        else:
            self.checks.stats['idle_syntax'] += 1
        assert self.draw(ev) == name
        self.checks.equations[max(len(todo)-1, 0)] += 1
        for r, x in todo:
            got = self.play(path, r, x)
        assert not todo or got == name
        self.verify(name)

    def key(self):
        return self.c, self.a

    def returned(self):
        return self.c.op == 'done', self.a.op == 'val'

    def moves(self, rng=None):
        return graph_moves(self.a, (), rng)

    def exit(self):
        """Both sides have returned. The code prints the two banks."""
        assert all(self.returned())
        g = readout(self.a)
        check_finish(self.a, Redex((), 'finish'), g)
        syn.rep(self.c.data[0], self.a.data[0]+self.a.data[1])
        self.compare()
        return g


class Wires(Player):
    """A phase of a literal edge. The box is None until a side is chosen.
    The witness t names the wires at each packet and returned part."""
    literal = True

    def __init__(self, p, q, l, r, checks, context=False):
        super().__init__(p, q, l, r, checks, context)
        self.a = self.t = None
        self.verify('open')

    def relate(self):
        if self.a is not None:
            return syn.cast(self.c, self.t, self.a)
        assert self.c.op == 'cut'
        p, q = self.c.data[3:]
        syn.rep(p, self.l)
        return [((), 'cut', 'edge'), (((), None), q, syn.rep(q, self.r))]

    def start(self, rule):
        """Open the box on the side of the strategy."""
        side = 'copiesL' if rule in ('left', 'dropL') else 'copiesR'
        a = opening(self.l, self.r, side)
        check_start(self.l, self.r, Redex((), side), a)
        self.a = a
        bank = a.l
        if bank[0].sites:
            self.t = Trail('send', ((bank[0], True),)+tuple((x, False) for x in bank[1:]))
        else:
            self.t = Trail('done', (bank[1:], frozenset()))
        name = ('take', not a.swapped) if bank[0].sites else ('drop',)
        self.graph.append(name)
        self.checks.beats[side] += 1
        return name

    def place(self, path):
        """The path of a frame in the witness."""
        return path[1:] if self.a is not None and self.a.swapped else path

    def forward(self, path, rule, arg=None):
        c = walk(self.c, path)
        if rule == 'expose':
            assert self.play(path, rule, arg) == SILENT
        elif c.op == 'cut':
            assert self.play(path, rule, arg) == self.start(rule)
        else:
            where = self.place(path)
            hit = None
            if rule == 'cross':
                new, hit = syn.follow(c, walk(self.t, where))
                self.t = replace(self.t, where, new)
            elif c.op != 'turn':
                self.t = replace(self.t, where, syn.folded(c, walk(self.t, where)))
            name = self.play(path, rule, arg)
            assert (name == ('plug',)) == (hit is not None)
            if hit is not None:
                hit, = hit
                self.copied(hit)
            else:
                self.checks.stats['idle_box'] += 1
        assert syn.vital(self.c)
        self.verify(self.syntax[-1])

    def copied(self, hit):
        ev = Redex((), 'copy', hit)
        b = advance(self.a, ev)
        check_edge(self.a, ev, b, self.checks.stats)
        self.a = b
        self.graph.append(('plug',))
        self.checks.beats['copy'] += 1

    def reflect(self, ev, rng=None):
        """The graph chooses a side or the next copy."""
        equations = 0
        if self.a is None:
            bank, other = (self.l, self.r)[::1 if ev.rule == 'copiesL' else -1]
            left = ev.rule == 'copiesL'
            k = 3 if left else 4
            if bank[0].sites:
                rule = 'left' if left else 'right'
                self.forward((), 'expose', (k, self.code(bank, rng, True)))
                self.forward((), 'expose', (7-k, self.code(other, rng, True)))
                equations = 2
            else:
                rule = 'dropL' if left else 'dropR'
                self.forward((), 'expose', (k, ('wk', bank[0].f, self.code(bank[1:], rng))))
                equations = 1
            self.forward((), rule)
        else:
            assert ev.rule == 'copy' and ev.arg in self.a.pending
            before = self.a.pending
            path = (0,) if self.a.swapped else ()
            # Follow the wire to the packet that still has it.
            while (t := walk(self.t, self.place(path))).op != 'send':
                path += (next(i for i in range(len(t.children))
                              if ev.arg in pending(t.children[i])),)
            if syn.bits(walk(self.c, path).data[4]) is None or rng:
                self.forward(path, 'expose', (4, read(t.data, rng, self.context)))
                equations = 1
            while True:
                self.forward(path, 'cross')
                if self.a.pending != before:
                    break
                t = walk(self.t, self.place(path))
                if t.op != 'send':
                    path += (next(i for i in range(len(t.children))
                                  if ev.arg in pending(t.children[i])),)
            assert before-self.a.pending == {ev.arg}
        self.checks.stats['most_equations_literal'] = max(
            self.checks.stats['most_equations_literal'], equations)
        assert equations <= (1 if self.a.partial.site and ev.rule == 'copy' else 2)

    def settle(self, path=()):
        """The box is complete. The syntax returns without another copy."""
        assert not self.a.pending
        while self.c.op != 'done':
            where, move = next(iter(strategy_moves(self.c)))
            expand(self, where, move)
            assert self.syntax[-1] != ('plug',)

    def key(self):
        return self.c, self.t, self.a and (self.a.swapped, self.a.pending)

    def returned(self):
        return self.c.op == 'done', self.a is not None and not self.a.pending

    def moves(self, rng=None):
        if self.a is not None:
            return [Redex((), 'copy', i) for i in sorted(self.a.pending)]
        rows = {'copiesL': (self.l, self.r), 'copiesR': (self.r, self.l)}
        return [Redex((), k) for k, (x, y) in rows.items() if not x[0].sites or y[0].sites]

    def exit(self):
        assert all(self.returned())
        g = readout(self.a)
        check_finish(self.a, Redex((), 'finish'), g)
        self.compare()
        return g


def pending(t):
    """The hits below the marks of the packets of a witness."""
    if t.op == 'send':
        return {u for x, m in t.data if m for u in x.ends}
    return set().union(*map(pending, t.children)) if t.children else set()


def strategy_moves(c, path=(), rng=None):
    """Every present redex of the state. A receiver may first be replaced
    by any code for the same drawing that ends with another rule."""
    op, d, ch = c
    if op == 'cut':
        x, y = syn.value(d[3])[0], syn.value(d[4])[0]
        if not x.sites:
            yield path, 'dropL'
        if not y.sites:
            yield path, 'dropR'
        if x.sites and y.sites:
            if syn.face(d[0]):
                yield path, 'left'
            if syn.face(syn.dual(d[0])):
                yield path, 'right'
    elif op == 'send':
        w = tuple(zip(syn.value(d[4]), (m for _, m in d[3]), strict=True))
        for item in menu(w, rng):
            yield path, item
    elif all(x.op == 'done' for x in ch) and ch:
        if op == 'fire':
            yield path, 'first'
            yield path, 'second'
        else:
            yield path, 'resume' if op == 'wait' else 'close'
    for i, x in enumerate(ch):
        yield from strategy_moves(x, path+(i,), rng)


def expand(pair, path, move, rng=None):
    """The equations that show a rule, followed by the rule."""
    c = walk(pair.c, path)
    d = c.data
    if c.op == 'cut':
        xs, ys = syn.value(d[3]), syn.value(d[4])
        if move == 'dropL':
            pair.forward(path, 'expose', (3, ('wk', d[0], pair.code(xs[1:], rng))))
        elif move == 'dropR':
            pair.forward(path, 'expose', (4, ('wk', ys[0].f, pair.code(ys[1:], rng))))
        else:
            pair.forward(path, 'expose', (3, pair.code(xs, rng, True)))
            pair.forward(path, 'expose', (4, pair.code(ys, rng, True)))
        pair.forward(path, move)
    elif c.op == 'send':
        order, rule, arg = move
        w = tuple(zip(syn.value(d[4]), (m for _, m in d[3]), strict=True))
        p = pair.last(tuple(w[i] for i in order), rule, arg, rng)
        if order != tuple(range(len(order))):
            pair.forward(path, 'expose', (4, ('ex', syn.inverse(order), p)))
            pair.forward(path, 'cross')
            path += (0,)
        else:
            pair.forward(path, 'expose', (4, p))
        pair.forward(path, 'cross')
    else:
        if c.op == 'fire':
            zs = syn.value(d[4])
            pair.forward(path, 'expose', (4, ('par', pair.code(
                (zs[0].child(0), zs[0].child(1))+zs[1:], rng))))
        pair.forward(path, move)


def single(pair, path, move):
    """The equations for one rule and then exactly one named move. If the
    rule is not at the head, the move is the exchange that brings it there."""
    c = walk(pair.c, path)
    if c.op == 'send' and move[0] != tuple(range(len(move[0]))):
        order = move[0]
        w = tuple(zip(syn.value(c.data[4]), (m for _, m in c.data[3]), strict=True))
        p = read(tuple(w[i] for i in order), None, pair.context)
        pair.forward(path, 'expose', (4, ('ex', syn.inverse(order), p)))
        pair.forward(path, 'cross')
    else:
        expand(pair, path, move)


def graph_moves(a, path=(), rng=None):
    """Every present redex of the panel, up to blank halves and routes
    that show no rule."""
    op, d, ch = a
    if op == 'cut':
        x, y = d[1][0], d[2][0]
        if not x.sites:
            yield Redex(path, 'eraseL')
        if not y.sites:
            yield Redex(path, 'eraseR')
        if x.sites and y.sites:
            yield Redex(path, 'left' if syn.face(x.f) else 'right')
    elif op == 'send':
        seen = set()
        for order, rule, arg in menu(d[3], rng):
            if order == tuple(range(len(order))):
                yield Redex(path, rule, arg)
            elif order not in seen:
                seen.add(order)
                yield Redex(path, 'route', order)
    elif op == 'joint':
        x, y = d[0][0], d[1][0]
        if x.sites and y.sites:
            yield Redex(path, 'join')
        else:
            if not x.sites:
                yield Redex(path, 'brokenL')
            if not y.sites:
                yield Redex(path, 'brokenR')
    elif op == 'loss':
        wires = sorted(forced(*d))
        for i in wires:
            yield Redex(path, 'delete', i)
        if not wires:
            yield Redex(path, 'clear')
    elif op == 'zip':
        yield Redex(path, 'merge' if d[1] else 'nil')
    elif ch and all(x.op == 'val' for x in ch):
        if op == 'fire':
            yield Redex(path, 'firstL')
            yield Redex(path, 'firstR')
        else:
            yield choose(a, 0, False)._replace(path=path)
    for i, x in enumerate(ch):
        yield from graph_moves(x, path+(i,), rng)


# Strategies. Each move is named on one side and answered on the other.

def scripted(player, copy, reverse):
    """The next move of the syntax when it follows the present codes."""
    c, path = player.c, ()
    while (k := next((i for i, x in enumerate(c.children) if x.op != 'done'), None)) is not None:
        c, path = c.children[k], path+(k,)
    d = c.data
    if c.op == 'cut':
        x, y = syn.value(d[3])[0], syn.value(d[4])[0]
        if not x.sites or not y.sites:
            return path, 'dropL' if not x.sites and (copy or y.sites) else 'dropR'
        left = copy if isinstance(d[0], int) else d[0][0] == '&'
        return path, 'left' if left else 'right'
    if c.op == 'send':
        return path, 'cross'
    if c.op == 'fire':
        return path, 'second' if reverse else 'first'
    return path, 'resume' if c.op == 'wait' else 'close'


def syntax_run(player, copy=1, reverse=False, rng=None, limit=4096):
    """The syntax chooses every move. A generator picks any enabled rule."""
    for _ in range(limit):
        if player.c.op == 'done':
            break
        if rng:
            expand(player, *rng.choice(list(strategy_moves(player.c, (), rng))), rng)
        else:
            path, move = scripted(player, copy, reverse)
            if move == 'cross':
                player.forward(path, move)
            else:
                expand(player, path, move)
    player.settle(())
    player.verify('exit')
    return player.exit()


def graph_run(player, copy=1, reverse=False, policy='left', rng=None, limit=4096):
    """The graph chooses every move."""
    for _ in range(limit):
        if player.a is not None and player.returned()[1]:
            break
        if rng:
            # Exchanges can go on forever. Each one shows a rule, so there
            # is another move and it is taken at least every second time.
            every = list(player.moves(rng))
            work = [ev for ev in every if ev.rule != 'route']
            ev = rng.choice(work if work and rng.randrange(2) else every)
        elif player.a is None:
            left = scripted(player, copy, reverse)[1] in ('left', 'dropL')
            ev = Redex((), 'copiesL' if left else 'copiesR')
        else:
            ev = choose(player.a, copy, reverse, policy)
        player.reflect(ev, rng)
    if player.literal:
        player.settle()
    player.verify('exit')
    return player.exit()


def begin(checks, x, i, y, j, rng=None, context=False):
    """A related pair for two given drawings and their ports."""
    l, _ = slots(x, i)
    r, _ = slots(y, j)
    kind = Wires if isinstance(l[0].f, int) else Pair
    return kind(code(l, rng, context, True), code(r, rng, context, True), l, r, checks, context)


# Trees. A term is ('leaf', roots, code) or ('cut', edge, left, right).

def leaves(t):
    if t[0] == 'leaf':
        yield t
    else:
        yield from leaves(t[2])
        yield from leaves(t[3])


def frontier(t, path=()):
    """The pending cuts with their places."""
    if t[0] == 'cut':
        yield t[1], path
        for i in (0, 1):
            yield from frontier(t[2+i], path+(i,))


def place(t, path):
    for i in path:
        t = t[2+i]
    return t


def fill(t, path, u):
    if not path:
        return u
    i = 2+path[0]
    return t[:i]+(fill(t[i], path[1:], u),)+t[i+1:]


def assemble(tree, parts, order):
    """One bracketing. The first edge of the order has two leaves."""
    pool = [(set(roots), ('leaf', roots, p)) for roots, p in parts]
    for e in order:
        a, b = tree.cuts[e]
        x, = (u for u in pool if a in u[0])
        y, = (u for u in pool if b in u[0])
        assert x is not y
        pool = [u for u in pool if u is not x and u is not y]
        pool.append((x[0] | y[0], ('cut', e, x[1], y[1])))
    (_, t), = pool
    return t


class Stage:
    """A term and a tree state. They are compared at every checkpoint."""

    def __init__(self, tree, order, checks, block):
        self.tree, self.checks, self.block = tree, checks, block
        self.blocks, self.pending = tree.initial(), set(tree.cuts)
        self.term = assemble(tree, [(b.roots, code(self.row(b.roots), checks.rng))
                                    for b in self.blocks], order)
        self.verify()

    def component(self, roots):
        b, = (b for b in self.blocks if set(b.roots) == set(roots))
        return b

    def row(self, roots):
        """The present drawing at these sockets, in this order."""
        b = self.component(roots)
        bank = slots(b.proof, 0)[0]
        return tuple(bank[b.roots.index(z)] for z in roots)

    def boundary(self, t):
        """The free sockets of a term. Each cut uses its own two."""
        if t[0] == 'leaf':
            roots, p = t[1:]
            assert syn.judge(p) == tuple(self.tree.formulas[z] for z in roots)
            return roots
        a, b = self.tree.cuts[t[1]]
        x, y = map(self.boundary, t[2:])
        assert x.count(a) == y.count(b) == 1, 'a cut is at another socket'
        assert not set(x) & set(y)
        return tuple(z for z in x+y if z not in (a, b))

    def verify(self):
        """The relation at a stable state."""
        assert sorted(self.boundary(self.term)) == sorted(self.tree.external)
        assert Counter(e for e, _ in frontier(self.term)) == Counter(self.pending)
        parts = list(leaves(self.term))
        assert len(parts) == len(self.blocks) == len(self.pending)+1
        for _, roots, p in parts:
            syn.rep(p, self.row(roots))
        self.checks.stats['checkpoints'] += 1
        if hasattr(self.checks.viewer, 'checkpoint'):
            self.checks.viewer.checkpoint(self)

    def ready(self):
        """Edges whose two premises are finished proofs."""
        return {e for e, path in frontier(self.term)
                if all(t[0] == 'leaf' for t in place(self.term, path)[2:])}

    def open(self, e):
        """Name one pending edge and list the sockets of its two sides."""
        assert e in self.ready() and e in self.pending
        path, = (path for f, path in frontier(self.term) if f == e)
        sides = []
        for leaf, port in zip(place(self.term, path)[2:], self.tree.cuts[e], strict=True):
            roots, p = leaf[1:]
            i = roots.index(port)
            if i:
                p = 'ex', (i,)+tuple(k for k in range(len(roots)) if k != i), p
            rest = roots[:i]+roots[i+1:]
            sides.append((rest, self.row((port,)+rest), p))
        (xs, l, p), (ys, r, q) = sides
        kind = Wires if isinstance(l[0].f, int) else Pair
        self.active = e, path, xs+ys
        player = kind(p, q, l, r, self.checks)
        assert player.goal == tuple(self.tree.formulas[z] for z in xs+ys)
        return player

    def close(self, player, g):
        """Replace the cut by its result and remove just this edge."""
        e, path, roots = self.active
        x, y = (self.component(t[1]) for t in place(self.term, path)[2:])
        others = [b for b in self.blocks if b is not x and b is not y]
        self.term = fill(self.term, path, ('leaf', roots, player.c.data[0]))
        self.blocks = others+[self.block(x.nodes | y.nodes, roots, g)]
        self.pending.remove(e)
        self.active = None
        self.verify()

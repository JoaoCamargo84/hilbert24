"""Aligned replays for G8f. Run without -O. Use --help for single traces.

The syntax and the graph run by their own rules. stepwise_cut compares
the two present objects after every move and never runs either side.
eliminate from G8b is used only at the end of a phase.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations, product
import random

if __package__:
    from . import stepwise_cut as syn
    from .check_g8a import double, fixtures as literals, paired, recognize
    from .check_g8b import cases, controls, empty, fan, port_last, same_over_target
    from .check_g8c import Block, Tree, fixtures as trees, labelled_trees, recognize_valid
    from .check_g8d import connected_heads, damaged
    from .compound_cut import dual, eliminate, route
    from .elementary_check import check_batch, check_edge, signature
    from .elementary_cut import (Cell, Copies, Redex, advance, allocate, proof, replace, slots,
                                 walk)
    from .stepwise_play import (SEED, Checks, Stage, begin, code, graph_run, single,
                                strategy_moves, syntax_run)
else:
    import stepwise_cut as syn
    from check_g8a import double, fixtures as literals, paired, recognize
    from check_g8b import cases, controls, empty, fan, port_last, same_over_target
    from check_g8c import Block, Tree, fixtures as trees, labelled_trees, recognize_valid
    from check_g8d import connected_heads, damaged
    from compound_cut import dual, eliminate, route
    from elementary_check import check_batch, check_edge, signature
    from elementary_cut import (Cell, Copies, Redex, advance, allocate, proof, replace, slots,
                                walk)
    from stepwise_play import (SEED, Checks, Stage, begin, code, graph_run, single,
                               strategy_moves, syntax_run)


F = ('&', 1, 2)


def fading():
    """The first principal cut erases a branch that has the only hit of
    the second disjunct. The pending child then has a blank head."""
    p, q, r = 1, 2, 3
    x = paired([('&', ('|', p, q), r), -p, -r], [(0, 0, 0), (1,), (0, 1), (2,)], [(0, 2)])
    y = paired([('|', ('&', -p, -q), -r), p, ('&', q, r)],
               [(0, 0, 0), (1,), (0, 0, 1), (2, 0), (0, 1), (2, 1)], [(0, 2), (3, 5)])
    return x, y


def threefold():
    """Three copies of one conjunction, joined by a tensor of the context."""
    seq = [F, ('&', -1, ('&', -1, -1)), -2]
    sites = [s for t in ((1, 0), (1, 1, 0), (1, 1, 1)) for s in ((0, 0), t, (0, 1), (2,))]
    edges = [(4*i, 4*i+2) for i in range(3)]+[(1, 5), (1, 9), (5, 9)]
    return paired(seq, sites, edges), fan(dual(F))


def examples():
    """The traces of the milestone: name, two ports, copy, reverse, context."""
    x, y = double(1), double(-1)
    yield 'left', x, 1, y, 1, 1, False, False
    yield 'right', x, 1, y, 1, 0, False, False
    blank, hit = paired([1, 2, -2], [(1,), (2,)]), paired([-1, 1], [(0,), (1,)])
    other = paired([-1, 3, -3], [(1,), (2,)])
    yield 'empty-left', blank, 0, hit, 0, 1, False, False
    yield 'empty-right', paired([1, -1], [(0,), (1,)]), 0, other, 0, 0, False, False
    yield 'empty-both', blank, 0, other, 0, 0, False, False
    yield 'blank', empty(F), 0, fan(dual(F)), 0, 1, False, False
    yield 'copies', *(z for g in threefold() for z in (g, 0)), 1, False, False
    yield 'damage', *(z for g in damaged(False) for z in (g, 0)), 1, False, True
    yield 'first', fan(F), 0, fan(dual(F)), 0, 1, False, False
    yield 'second', fan(F), 0, fan(dual(F)), 0, 1, True, False
    c = list(controls())[3]
    yield 'C', c[0], 0, c[1], 0, 1, False, False
    yield 'fading', *(z for g in fading() for z in (g, 0)), 1, False, False


# Text for one trace.

def show(f):
    if isinstance(f, int):
        return '~'*(f < 0)+chr(ord('p')+abs(f)-1)
    return f'({show(f[1])} {f[0]} {show(f[2])})'


def text(p):
    op = p[0]
    if op == 'ax':
        return show(p[1])
    if op == 'cut':
        return f'CUT[{show(p[1])}]({text(p[2])}, {text(p[3])})'
    if op == 'ex':
        return f'ex[{" ".join(map(str, p[1]))}]({text(p[2])})'
    if op == 'wk':
        return f'wk[{show(p[1])}]({text(p[2])})'
    if op in ('par', 'ctr'):
        return f'{op}({text(p[1])})'
    return f'{op}{p[1]}({text(p[2])}, {text(p[3])})'


def cell(x, mark=False):
    return '*'*mark+show(x.f)+'{'+' '.join(map(str, sorted(x.ends, key=abs)))+'}'


def bank(xs):
    return '['+', '.join(map(cell, xs))+']'


def links(a, path=()):
    """The links of a panel that are still to be used."""
    op, d, ch = a
    if op in ('cut', 'joint', 'val'):
        rows = d[1:] if op == 'cut' else d
        body = ' | '.join(map(bank, rows))
    elif op == 'send':
        body = bank(d[2])+' to ['+', '.join(cell(x, m) for x, m in d[3])+']'
    elif op in ('fire', 'wait'):
        body = 'pending '+bank(d[1] if op == 'fire' else d[6])
        body += '' if op == 'fire' else ' after the '+('second' if d[0] else 'first')
    elif op == 'zip':
        body = f'{bank(d[0])} then {bank(d[1])} + {bank(d[2])}'
    elif op == 'loss':
        body = f'{bank(d[0])} dead {sorted(d[1])}'
    elif op == 'route':
        body = 'order '+' '.join(map(str, d[1]))
    elif op in ('again', 'push'):
        body = bank(d if op == 'push' else d[0])
    else:
        body = ''
    yield '.'.join(map(str, path)) or 'root', op, body
    for i, x in enumerate(ch):
        yield from links(x, path+(i,))


def at(path):
    return '.'.join(map(str, path)) or 'root'


def outline(tree, t):
    if t[0] == 'leaf':
        return f'{" ".join(f"{v}.{i}" for v, i in t[1])}: {text(t[2])}'
    a, b = tree.cuts[t[1]]
    ports = f'{a[0]}.{a[1]}-{b[0]}.{b[1]}'
    return f'CUT {t[1]} [{ports}]({outline(tree, t[2])} ; {outline(tree, t[3])})'


class Printer:
    def __init__(self):
        self.n = 0

    def checkpoint(self, stage):
        """A stable state. Sockets are written as vertex.address."""
        print(f'== checkpoint, pending {sorted(stage.pending)}')
        print('  term   ', outline(stage.tree, stage.term))
        for b in stage.blocks:
            print('  graph  ', sorted(b.nodes), bank(stage.row(b.roots)))

    def __call__(self, player, note):
        name = note if isinstance(note, str) else ' '.join(map(str, note))
        print(f'[{self.n}] {name}')
        self.n += 1
        print('  term   ', text(player.term))
        a = player.a
        if a is None:
            print('  box     not opened', bank(player.l), '|', bank(player.r))
        elif isinstance(a, Copies):
            made = (f'{i}:{u}@{at(s)}' for (i, u), s in sorted(a.partial.site.items()))
            print('  box     receiver', bank(a.l), 'template', bank(a.r))
            print('          pending', sorted(a.pending), 'vertices', ' '.join(made))
        else:
            for k, (where, op, body) in enumerate(links(a)):
                print('  links  ' if not k else '         ', where, op, body)
        for (frame, i), where, f, m in player.owned:
            who = f'frame {at(frame)}'+(f' socket {i}' if i is not None else '')
            print(f'  cut     at {at(where)} on {show(f)} owned by {who}, template wires',
                  ' '.join(f'{u}>{v}' for u, v in sorted(m.items())))
        print('  match  ', ' '.join(f'{at(w)}:{op}~{target}' for w, op, target in player.log))


# Replays.

def phase(checks, group, x, i, y, j, copy, reverse, by, *, context=False, rng=None):
    """One phase in one direction. Fixed choices are compared with G8b."""
    player = begin(checks, x, i, y, j, rng, context)
    if by == 'syntax':
        g = syntax_run(player, copy, reverse, rng)
    else:
        g = graph_run(player, copy, reverse, 'context' if context else 'left', rng)
    info = recognize_valid(g, checks.stats)
    if rng is None:
        if context:
            assert i == 0
            x, i = port_last(x), len(x.seq)-1
        ref = eliminate(x, i, y, j, copy=copy, reverse=reverse)
        assert same_over_target(g, ref), (group, by, copy, reverse)
        checks.stats['fixed_choices'] += 1
    else:
        checks.stats['random_choices'] += 1
    checks.stats[group, by] += 1
    return player, g, info


def faded(x, y, by):
    """The pending disjunct has one hit when the first cut opens. It has
    none when the second one opens, so that cut is a default."""
    played = snapshots(x, 0, y, 0, by=by)
    first = next(p for p in played if p.a.op == 'wait')
    second = next(p for p in played if p.a.op == 'seal')
    assert len(first.a.children[0].data[2][1].sites) == 1
    assert not second.a.children[0].data[2][0].sites
    assert not syn.value(second.c.children[0].data[4])[0].sites
    assert ('drop',) in second.syntax+played[-1].syntax[len(second.syntax):]
    later = [n for n in played[-1].syntax[len(second.syntax):] if n[0] not in ('silent',)]
    assert later[0] == ('drop',)


def named(checks):
    """Every required trace, led by the syntax and led by the graph."""
    kept = {}
    for name, x, i, y, j, copy, rev, context in examples():
        for by in ('syntax', 'graph'):
            old = checks.beats.copy(), checks.moves.copy()
            checks.stats['most_cuts'] = checks.stats['most_marks'] = 0
            player, g, info = phase(checks, 'named', x, i, y, j, copy, rev, by, context=context)
            beats, moves = checks.beats-old[0], checks.moves-old[1]
            most, marks = checks.stats['most_cuts'], checks.stats['most_marks']
            checks.say(f'trace {name:12}{by:7}', 'syntax', len(player.syntax),
                       'graph', len(player.graph), 'visible', len(player.heard(player.syntax)),
                       'cuts', most, 'marks', marks, 'vertices', len(g.site))
            kept[name, by] = g
            if name in ('left', 'right'):
                assert moves['take', name == 'left'] == 1 and beats['copy'] == 2
            if name.startswith('empty') or name == 'blank':
                assert moves['drop',] == 1 and not beats['copy']
            if name == 'copies':
                assert marks == 3 and moves['split',] >= 2
            if name == 'damage':
                assert beats['delete'] == 3 and beats['tensor'] >= 1 and len(g.site) == 4
            if name in ('first', 'second'):
                assert moves['main', name == 'second'] == 1 and moves['resume',] == 1
            if name == 'C':
                assert moves['split',] >= 1 and len(g.site) == 8
            if name == 'fading':
                assert moves['resume',] >= 1 and moves['drop',] >= 2
                faded(x, y, by)
        assert same_over_target(kept[name, 'syntax'], kept[name, 'graph'])
    assert not same_over_target(kept['left', 'graph'], kept['right', 'graph'])


def atomic(checks):
    """The G8a grid inside the G6 image, with both sides of the copy."""
    sides = [[(g, i) for g, i in literals(p) if recognize(g).image.join_ok] for p in (1, -1)]
    for (x, i), (y, j), copy in product(*sides, (0, 1)):
        for by in ('syntax', 'graph'):
            phase(checks, 'literal', x, i, y, j, copy, False, by)
            phase(checks, 'literal', x, i, y, j, copy, False, by, rng=checks.rng)


def compounds(checks, part=0, parts=1):
    """The G8b cases and the new ones. The two sides lead in turn."""
    pairs = [(x, y) for x, y, _ in cases()]
    pairs += [damaged(False), damaged(True), connected_heads(False), connected_heads(True),
              fading(), threefold()]
    for n, (x, y) in enumerate(pairs):
        if n % parts != part:
            continue
        checks.stats['compound_pairs'] += 1
        for k, ((l, r), rev) in enumerate(product(((x, y), (y, x)), (False, True))):
            by = ('syntax', 'graph')[(n+k) % 2]
            phase(checks, 'compound', l, 0, r, 0, k % 3 // 2, rev, by)
            if len(x.site)+len(y.site) <= 20 and k in (0, 3):
                phase(checks, 'compound', l, 0, r, 0, 1, rev, by, rng=checks.rng)


def canonical(stage):
    """The result over the fixed external sockets."""
    b, = stage.blocks
    roots = stage.tree.external
    return route(b.proof, tuple(stage.tree.formulas[z] for z in roots),
                 [(roots.index(z),) for z in b.roots])


def schedule(checks, tree, order, options, *, seeds=()):
    """One program of edges. Each entry chooses a side, a copy, an order
    of the principal pair and maybe random moves."""
    stage = Stage(tree, order, checks, Block)
    tree.check(stage.blocks, stage.pending, checks.stats)
    for e, (by, copy, rev, rng) in zip(order, options, strict=True):
        before = stage.blocks
        player = stage.open(e)
        g = (syntax_run(player, copy, rev, rng) if by == 'syntax'
             else graph_run(player, copy, rev, 'left', rng))
        stage.close(player, g)
        tree.check(stage.blocks, stage.pending, checks.stats)
        # Every other component is the same object as before.
        assert sum(b in before for b in stage.blocks) == len(before)-2
        checks.stats['tree_phases'] += 1
    checks.stats['programs'] += 1
    assert not stage.pending and stage.term[0] == 'leaf'
    return canonical(stage)


def ten(checks, by='syntax'):
    """The G8c example. The two edges copy from different sides, and the
    result has ten vertices. It exists for this order of the edges only."""
    tree = dict(trees())['order']
    g = schedule(checks, tree, ('e', 'f'), [(by, 0, False, None), (by, 1, False, None)])
    assert len(g.site) == 10
    return g


def classes(gs):
    out = []
    for g in gs:
        if not any(same_over_target(g, h) for h in out):
            out.append(g)
    return out


def choices(checks, tree, order):
    """Both sides lead, with every fixed choice, and random moves."""
    fixed = [[(copy, rev) for copy in (0, 1) for rev in (False, True)
              if not rev or not isinstance(tree.formulas[tree.cuts[e][0]], int)] for e in order]
    for row in product(*fixed):
        for by in ('syntax', 'graph'):
            yield [(by, copy, rev, None) for copy, rev in row]
    for by in ('syntax', 'graph'):
        yield [(by, 1, False, checks.rng) for _ in order]


def forests(checks, name):
    """All orders of one G8c fixture, or the tree without an edge."""
    tree = dict(trees()).get(name) or Tree([paired([1, -1], [(0,), (1,)])], {})
    assert name == 'zero' or tree.cuts
    found = {}
    for n, order in enumerate(permutations(tree.cuts)):
        options = list(choices(checks, tree, order))
        if name in ('branch', 'compound'):
            # Rotate through the fixed choices, and keep one random program.
            options = [options[n % (len(options)-2)], options[-1-n % 2]]
        found[order] = classes([schedule(checks, tree, order, row) for row in options])
        checks.stats['orders'] += 1
    sizes = {' '.join(o): sorted(len(g.site) for g in gs) for o, gs in found.items()}
    if name != 'branch':
        checks.say('tree', name, sizes)
    if name == 'order':
        compare_orders(checks, tree, found)
        assert same_over_target(ten(checks, 'syntax'), ten(checks, 'graph'))
    if name == 'C':
        assert {len(g.site) for g in found['e', 'f']} == {10, 12}
    if name == 'zero':
        (order, (g,)), = found.items()
        assert order == () and same_over_target(g, tree.proofs[0])


def labelled(checks):
    """Every labelled tree with at most four vertices. The bracketing and
    the program are chosen apart. An edge can go when it is ready."""
    for n, (_, tree) in enumerate(labelled_trees(random.Random(804))):
        order = list(tree.cuts)
        checks.rng.shuffle(order)
        stage = Stage(tree, order, checks, Block)
        program = []
        while stage.pending:
            program.append(e := checks.rng.choice(sorted(stage.ready())))
            player = stage.open(e)
            run = (syntax_run, graph_run)[(n+len(program)) % 2]
            stage.close(player, run(player, rng=checks.rng))
            tree.check(stage.blocks, stage.pending, checks.stats)
        checks.stats['labelled_trees'] += 1
        checks.stats['other_program'] += int(program != order)


def compare_orders(checks, tree, found):
    """The same term data, two orders of the edges. Two classes of the
    first order have ten vertices and are lost by the second."""
    for order in found:
        # The bracketing fixes the first edge. The other one is not ready.
        stage = Stage(tree, order, checks, Block)
        assert stage.ready() == {order[0]}
    pairs = {o: {(len(g.fibre(2)), len(g.fibre(5))): g for g in gs} for o, gs in found.items()}
    first, second = pairs['e', 'f'], pairs['f', 'e']
    assert set(first) == {(1, 1), (1, 2), (2, 1), (2, 2)} and set(second) == {(1, 1), (2, 2)}
    for i, g in first.items():
        for j, h in second.items():
            assert same_over_target(g, h) == (i == j)
    lost = set(first)-set(second)
    assert {len(first[k].site) for k in lost} == {10}
    checks.say('classes of e then f', sorted(first), 'of f then e', sorted(second),
               'lost', sorted(lost))


# Objects that differ from a genuine pair in one place.

def snapshots(x, i, y, j, copy=1, reverse=False, by='syntax'):
    """The pairs of one replay, in order."""
    out = []
    checks = Checks(viewer=lambda player, note: out.append(player.copy()))
    phase(checks, 'recorded', x, i, y, j, copy, reverse, by)
    return out


def refuse(checks, name, run, message):
    try:
        run()
    except AssertionError as e:
        assert str(e) == message, (name, str(e))
        checks.stats['rejected', name] += 1
    else:
        raise AssertionError(f'accepted: {name}')


def swap(xs, i, j):
    xs = list(xs)
    xs[i], xs[j] = xs[j], xs[i]
    return tuple(xs)


def corruptions(checks):
    """The types, the integrity of the links and the number of cuts accept
    every fake below. Only the relation of the two sides refuses it."""
    x, y, _ = list(controls())[3]
    played = snapshots(x, 0, y, 0)

    def sends(player, path=()):
        """All frames of a state with their paths."""
        todo = [((), player.c)]
        while todo:
            path, c = todo.pop()
            yield path, c, walk(player.a, path)
            todo += [(path+(i,), d) for i, d in enumerate(c.children)]

    done = set()
    for player in played:
        for path, c, a in sends(player):
            # Two tickets of equal formulas, neither of them marked.
            if a.op == 'route' and 'ticket' not in done:
                beta, back = a.data
                alpha = [beta[k] for k in back]
                equal = [(i, j) for j, (y, n) in enumerate(alpha)
                         for i, (x, m) in enumerate(alpha[:j])
                         if x.f == y.f and x != y and not m and not n]
                if equal:
                    fake = replace(player.a, path, a._replace(data=(beta, swap(back, *equal[0]))))
                    assert signature(fake) == signature(player.a)
                    refuse(checks, 'ticket', lambda: syn.match(player.c, fake, player.u, player.v),
                           'a ticket was moved')
                    done.add('ticket')
            # The wires of two marked copies in one packet.
            if a.op == 'send' and sum(m for _, m in a.data[3]) == 2 and 'copy' not in done:
                w = a.data[3]
                i, j = (k for k, (_, m) in enumerate(w) if m)
                fake = replace(player.a, path, a._replace(data=a.data[:3]+(swap(w, i, j),)))
                assert signature(fake) == signature(player.a)
                refuse(checks, 'copy name', lambda: syn.match(player.c, fake, player.u, player.v),
                       'the code prints another drawing')
                done.add('copy')
    # A finished proof that returns to the wrong one of two equal sockets.
    # Only the first of the two is hit.
    x = paired([F, -1, -2, -2], [(0, 0), (1,), (0, 1), (2,)], [(0, 2)])
    player = snapshots(x, 0, fan(dual(F)), 0)[-1]
    p, seq = player.c.data[0], player.goal
    assert seq[:3] == (-1, -2, -2)
    fake = syn.done(('ex', (0, 2, 1), p))
    assert syn.judge(syn.erase(fake)) == seq
    refuse(checks, 'returned socket', lambda: syn.match(fake, player.a, player.u, player.v),
           'the code prints another drawing')
    # The mark moves to another occurrence of the cut formula.
    x = paired([F, F, -1, -2], [(0, 0), (2,), (0, 1), (3,), (1, 0), (2,), (1, 1), (3,)],
               [(0, 2), (4, 6)])
    for player in snapshots(x, 0, fan(dual(F)), 0):
        c = player.c
        if c.op == 'send' and c.data[3][:2] == ((F, True), (F, False)):
            w = ((F, False), (F, True))+c.data[3][2:]
            fake = c._replace(data=c.data[:3]+(w,)+c.data[4:])
            e, g = syn.erase(c), syn.erase(fake)
            assert syn.judge(e, True) == syn.judge(g, True)
            (here, _), = syn.cuts(e)
            (there, _), = syn.cuts(g)
            assert here != there
            refuse(checks, 'cut address', lambda: syn.match(fake, player.a, player.u, player.v),
                   'a mark is at another socket')
            break
    # A literal copy with the name of the other hit.
    x, y = double(1), double(-1)
    for player in snapshots(x, 1, y, 1):
        a = player.a
        if a is not None and len(a.pending) == 1:
            made, = a.l[0].ends-a.pending
            other, = a.pending
            fake = allocate(a.l, a.r, a.swapped, frozenset({made}),
                            allocate(a.l, a.r, a.swapped, a.l[0].ends))
            check_batch(fake)
            assert fake.partial.seq == a.partial.seq
            assert len(fake.partial.site) == len(a.partial.site)
            assert {i for i, _ in fake.partial.site}-{0} == {other}
            refuse(checks, 'literal copy', lambda: syn.cast(player.c, player.t, fake),
                   'another copy is pending')
            break
    # Two pending edges of a tree with equal formulas exchange their names.
    tree = dict(trees())['branch']
    stage = Stage(tree, ('leaf', 'middle', 'blank', 'far'), checks, Block)
    assert tree.formulas[tree.cuts['leaf'][0]] == tree.formulas[tree.cuts['middle'][0]]

    def exchange(t):
        if t[0] == 'leaf':
            return t
        e = {'leaf': 'middle', 'middle': 'leaf'}.get(t[1], t[1])
        return 'cut', e, exchange(t[2]), exchange(t[3])

    stage.term = exchange(stage.term)
    refuse(checks, 'edge address', stage.verify, 'a cut is at another socket')


def discrimination(checks):
    """Compare every state with every panel of one phase. Related objects
    are at the same visible place of the run."""
    played = snapshots(fan(F), 0, fan(dual(F)), 0, by='graph')
    states, panels = {}, {}
    for player in played:
        place = tuple(player.heard(player.syntax))
        states.setdefault(player.c, place)
        panels.setdefault(player.a, place)
    related = 0
    for (c, v), (a, w) in product(states.items(), panels.items()):
        try:
            syn.match(c, a, played[0].u, played[0].v)
        except AssertionError:
            continue
        related += 1
        assert v == w
    checks.stats['compared'] += len(states)*len(panels)
    checks.stats['related'] += related
    checks.say('discrimination', len(states), 'states', len(panels), 'panels', related, 'related')


# Moves without an answer. Each one is a rule of its own system and is
# refused by the check on the target alone.

def limits(checks):
    # Compound. A mix leaves a packet with a blank socket and nothing else.
    # G8d allows it. No proof prints the packet, so no state is related.
    x = paired([F, 3, -1, -2], [(0, 0), (2,), (0, 1), (3,)], [(0, 2)])
    for player in snapshots(x, 0, fan(dual(F)), 0):
        if player.a.op == 'send' and not player.a.data[3][1][0].sites:
            break
    order = 0, 2, 3, 1
    single(player, (), (order, None, None))
    t, ev = player.a, Redex((0,), 'mix', 3)
    assert t.data[1] == order
    u = advance(t, ev)
    check_edge(t, ev, u, Counter())
    assert syn.lively(t) and not syn.lively(u)
    assert walk(u, (0, 1)).data[3] == ((Cell(3), False),)
    states = [player.c]+[new.c for new, _ in successors(checks, player)]
    for c in states:
        try:
            syn.match(c, u, player.u, player.v)
        except AssertionError:
            continue
        raise AssertionError('a state is related to a hitless part')
    checks.stats['rejected', 'hitless part'] += 1
    # Literal. A contraction shows a marked socket without a hit. No later
    # copy can use the mark, but the box would wait for nothing.
    l, _ = slots(paired([1, -1], [(0,), (1,)]), 0)
    r, _ = slots(paired([-1, 1], [(0,), (1,)]), 0)
    p = 'ctr', ('wk', 1, ('ax', 1))
    c = syn.State('send', (1, (1,), code(r), syn.port(1, (-1,)), p))
    assert syn.vital(c)
    name, d = syn.go(c, 'cross')
    assert name == ('split',) and not syn.vital(d)
    checks.stats['rejected', 'blank mark'] += 1
    # Turning one cut of a packet alone is a step of G8e on a subterm. It
    # leaves the synchronous strategy and has a result of its own.
    x, y = double(1), double(-1)
    l, _ = slots(x, 1)
    parts = [l[0].restrict(c) for c in l[0].components()]
    assert len(parts) == 2
    apart = proof(tuple(parts)+l[1:])
    _, one, _ = phase(checks, 'alone', apart, 0, y, 1, 0, False, 'syntax')
    _, two, _ = phase(checks, 'alone', one, 0, y, 1, 1, False, 'syntax')
    z = route(two, two.seq[:2], [(0,), (1,), (1,)])
    assert recognize(z).image.join_ok
    both = [eliminate(x, 1, y, 1, copy=copy, reverse=False) for copy in (0, 1)]
    assert z.seq == both[0].seq and not any(same_over_target(z, g) for g in both)
    checks.say('one cut of a packet alone', len(z.site), 'vertices, the two orientations',
               [len(g.site) for g in both])


# Bounded exploration. One bound for visible and one for silent moves.

def successors(checks, player):
    """Every enabled move on both sides with its answer."""
    seen = set()
    for path, move in strategy_moves(player.c):
        if isinstance(move, tuple) and move[0] != tuple(range(len(move[0]))):
            # Several rules can need the same exchange.
            if (path, move[0]) in seen:
                continue
            seen.add((path, move[0]))
        new = player.copy()
        single(new, path, move)
        checks.stats['explored_syntax'] += 1
        yield new, len(new.heard(new.syntax)) > len(player.heard(player.syntax))
    for ev in player.moves():
        new = player.copy()
        new.reflect(ev)
        checks.stats['explored_graph'] += 1
        yield new, len(new.heard(new.graph)) > len(player.heard(player.graph))


BOUNDS = {'left': (3, 12), 'blank': (1, 1), 'first': (17, 12), 'C': (6, 12), 'copies': (4, 12),
          'damage': (3, 12), 'fading': (19, 12)}


def exploration(checks, name):
    """Related pairs up to a number of visible moves and, between two of
    them, a number of silent moves. The rest is reported."""
    (x, i, y, j, *_), = (t[1:] for t in examples() if t[0] == name)
    depth, silent = BOUNDS[name]
    start = begin(checks, x, i, y, j)
    layer = {start.key(): start}
    pairs = moves = finished = quiet = 0
    for _ in range(depth+1):
        seen, after = dict(layer), {}
        todo = list(layer.values())
        for _ in range(silent+1):
            fresh = []
            for player in todo:
                pairs += 1
                finished += int(player.a is not None and all(player.returned()))
                for new, visible in successors(checks, player):
                    moves += 1
                    key = new.key()
                    if visible:
                        after.setdefault(key, new)
                    elif key not in seen:
                        seen[key] = new
                        fresh.append(new)
            todo = fresh
        quiet += len(todo)
        layer = after
    checks.say(f'explored {name:7} visible {depth} silent {silent}: pairs {pairs} moves {moves}',
               f'finished {finished} unexamined {len(layer)} beyond the first bound',
               f'{quiet} beyond the second')
    checks.stats['explored_pairs'] += pairs


PARTS = 6
JOBS = ([(named,), (corruptions,), (discrimination,), (limits,), (atomic,), (labelled,)]
        + [(exploration, name) for name in BOUNDS]
        + [(forests, name) for name in ('A', 'C', 'order', 'branch', 'compound', 'internal',
                                        'empty', 'zero')]
        + [(compounds, k, PARTS) for k in range(PARTS)])


def job(k):
    """One independent part with its own random numbers."""
    checks = Checks(SEED+k)
    run, *args = JOBS[k]
    run(checks, *args)
    return checks


def suite(workers=4):
    # Start with the long parts and report in the fixed order.
    long = compounds, forests, exploration, atomic
    order = sorted(range(len(JOBS)), key=lambda k: JOBS[k][0] not in long)
    with ProcessPoolExecutor(workers) as pool:
        parts = dict(zip(order, pool.map(job, order)))
    total = Checks()
    for k in range(len(JOBS)):
        for line in parts[k].lines:
            print(line)
        total.merge(parts[k])
    stats = total.stats
    assert sum(n for k, n in stats.items() if k[0] == 'rejected') == 8
    assert stats['syntax_returned_first'] and stats['graph_returned_first']
    assert stats['cut_owners'] and stats['labelled_trees'] == 21
    assert max(total.equations) == 2 and stats['most_equations_literal'] == 2
    names = {name[0] for name in total.moves}
    assert names == {'silent', 'drop', 'take', 'cross', 'split', 'plug', 'meet', 'main', 'resume',
                     'close'}
    print('Seed', SEED, 'jobs', len(JOBS))
    print('Clauses', {f'{c} {a}': n for (c, a), n in sorted(total.clauses.items())})
    print('Strategy', {' '.join(map(str, k)): n for k, n in sorted(total.moves.items(), key=str)})
    print('Graph', dict(sorted(total.beats.items())))
    print('Equations in one answer', dict(sorted(total.equations.items())))
    print('Silent graph moves in one answer', dict(sorted(total.quiet.items())))
    print('Checks', {k if isinstance(k, str) else ' '.join(k): n for k, n in stats.items()},
          'mismatches 0')
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    table = {t[0]: t[1:] for t in examples()}
    parser.add_argument('--trace', choices=[*table, 'ten'], help='print one aligned replay')
    parser.add_argument('--by', choices=('syntax', 'graph'), default='syntax',
                        help='the side that moves first')
    parser.add_argument('--seed', type=int, help='random moves instead of the fixed ones')
    args = parser.parse_args()
    if args.trace is None:
        suite()
        return
    checks = Checks(SEED if args.seed is None else args.seed, Printer())
    if args.trace == 'ten':
        ten(checks, args.by)
        return
    x, i, y, j, copy, rev, context = table[args.trace]
    phase(checks, args.trace, x, i, y, j, copy, rev, args.by, context=context,
          rng=None if args.seed is None else checks.rng)


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    main()

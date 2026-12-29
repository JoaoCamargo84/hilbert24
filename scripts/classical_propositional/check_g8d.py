"""G8d redex replay. Run without -O. Use --help for single-phase traces.

elementary_cut chooses and executes local links. elementary_check checks
their incidence independently. The G8a/G8b procedure is used only as an
oracle at stable boundaries, never to synthesize a redex.
"""
import argparse
from collections import Counter, defaultdict
from itertools import permutations, product
import json
from pathlib import Path
import random

if __package__:
    from .atomic_cut import cut
    from .check_g8a import double, fixtures as literals, paired, recognize, validate
    from .check_g8b import cases, controls, port_last, same_over_target
    from .check_g8c import Block, fixtures as trees, labelled_trees, recognize_valid
    from .check_g8c_pilot import hits
    from .compound_cut import dual, eliminate, route
    from .elementary_cut import (Cell, Copies, Panel, Redex, advance, ctx, opening, readout,
                                 replace, run, slots, walk)
    from .elementary_check import (check_edge, check_finish, check_start, signature, view)
else:
    from atomic_cut import cut
    from check_g8a import double, fixtures as literals, paired, recognize, validate
    from check_g8b import cases, controls, port_last, same_over_target
    from check_g8c import Block, fixtures as trees, labelled_trees, recognize_valid
    from check_g8c_pilot import hits
    from compound_cut import dual, eliminate, route
    from elementary_cut import (Cell, Copies, Panel, Redex, advance, ctx, opening, readout,
                                replace, run, slots, walk)
    from elementary_check import (check_edge, check_finish, check_start, signature, view)


SEED = 805
LIMIT = 4096
RULES = set("""chart copiesL copiesR copy finish eraseL eraseR left right swap
ax plugL plugR route returnRoute pad returnPad par returnPar add returnAdd
split mix tensor fire combine rebuild join brokenL brokenR delete clear dropL
dropR weave firstL firstR second seal again nil merge push""".split())


class Checks:
    def __init__(self):
        self.stats = Counter()
        self.hist = Counter()
        self.lengths = defaultdict(list)
        self.rng = random.Random(SEED)

    def report(self):
        for name, lens in self.lengths.items():
            print(name, 'count', len(lens), 'length', min(lens), '..', max(lens), 'sum', sum(lens))
        print('Seed', SEED, 'limit', LIMIT, 'internal steps per phase')
        print('Rules', dict(sorted(self.hist.items())))
        print('Checks', dict(self.stats), 'mismatches 0')


def damaged(flip):
    """One killed input. Its mate supports a nested join. Keep 6,-6."""
    f = ('&', 1, 2)
    bridge = ('&', 3, -2) if flip else ('&', -2, 3)
    x = paired([f, -1, bridge, ('&', -3, ('&', 4, 5)), -4, -5, 6, -6],
               [(0, 0), (1,), (0, 1), (2, int(flip)), (2, int(not flip)), (3, 0),
                (3, 1, 0), (4,), (3, 1, 1), (5,), (6,), (7,)],
               [(0, 2), (3, 4), (5, 6), (5, 8), (6, 8)])
    return x, paired([dual(f), 1], [(0, 0), (1,)])


def connected_heads(rev):
    """The two opposite disjuncts are mates. The first cut can copy the
    waiting hit, so the second must use the *returned* occurrence."""
    s = int(rev)
    sign = -1 if rev else 1
    x = paired([('&', 1, -1), -sign, -sign, sign],
               [(0, s), (1,), (0, s), (2,), (0, 1-s), (3,)], [(0, 4), (2, 4)])
    y = paired([('|', -1, 1)], [(0, 0), (0, 1)])
    return x, y


def encode(events):
    return [[list(p), n, sorted(a) if isinstance(a, frozenset) else a] for p, n, a in events]


def decode(stream):
    for path, name, arg in stream:
        assert name in RULES
        if name == 'route':
            arg = tuple(arg)
        elif name in ('add', 'split'):
            arg = frozenset(arg)
        yield Redex(tuple(path), name, arg)


def replay(l, r, events, checks, guard):
    """Reconstruct the intermediate graphs without calling the strategy."""
    assert 2 <= len(events) <= LIMIT+2
    first, last = events[0], events[-1]
    t = opening(l, r, first.rule)
    check_start(l, r, first, t)
    guard(t)
    waiting = {}
    for event in events[1:-1]:
        u = advance(t, event)
        check_edge(t, event, u, checks.stats)
        if event.rule in ('firstL', 'firstR'):
            assert event.path not in waiting
            first_cut = walk(u, event.path).children[0]
            waiting[event.path] = len(first_cut.data[2][1].sites)
        if event.rule == 'second':
            new_cut = walk(u, event.path).children[0]
            change = len(new_cut.data[2][0].sites) - waiting.pop(event.path)
            checks.stats['waiting_grew'] += int(change > 0)
            checks.stats['waiting_shrank'] += int(change < 0)
        guard(u)
        t = u
    assert not waiting
    g = readout(t)
    check_finish(t, last, g)
    assert g.seq == ctx(l[1:]+r[1:])
    checks.hist.update(e.rule for e in events)
    checks.stats['max_depth'] = max(checks.stats['max_depth'], max(len(e.path) for e in events))
    checks.stats['phases'] += 1
    checks.stats['redexes'] += len(events)
    return g


def phase(checks, group, x, i, y, j, copy, reverse, *, policy='left', ref=None,
          guard=lambda t: None, events=None):
    for g in (x, y):
        recognize_valid(g, checks.stats)
    l, li = slots(x, i)
    r, ri = slots(y, j)
    view(x, i, l, li)
    view(y, j, r, ri)
    if events is None:
        events = [ev for ev, _ in run(l, r, copy, reverse, policy, checks.rng, LIMIT)]
    # Replay from just the serializable choices and the two actual graphs.
    log = list(decode(json.loads(json.dumps(encode(events)))))
    assert log == events
    z = replay(l, r, log, checks, guard)
    info = recognize_valid(z, checks.stats)
    if ref is None:
        if policy == 'context':
            # Expose the context tensor first in the G8b presentation of x.
            # This changes only the selected root position. Its tail is fixed.
            assert i == 0
            x, i = port_last(x), len(x.seq)-1
        ref = eliminate(x, i, y, j, copy=copy, reverse=reverse)
    assert recognize_valid(ref, checks.stats) == info
    assert same_over_target(z, ref), (group, x.seq, i, y.seq, j, copy, reverse)
    checks.lengths[group].append(len(log))
    return z, info, log


def atomic(checks):
    """Use the full G6 part of the G8a grid, including unused ports."""
    sides = [[(g, i) for g, i in literals(p) if recognize(g).image.join_ok] for p in (1, -1)]
    checks.stats['atomic_pairs'] = len(sides[0])*len(sides[1])
    for (x, i), (y, j), c in product(*sides, (0, 1)):
        z, _, path = phase(checks, 'atomic', x, i, y, j, c, False, policy='random')
        receiver = (x, i) if path[0].rule == 'copiesL' else (y, j)
        count = len(receiver[0].fibre(receiver[1]))
        assert len(path) == count+2
        checks.stats['no_copies'] += int(count == 0)
        checks.stats['many_copies'] += int(count > 1)
        # The two literal identities use different residual destinations.
        if x.seq == (1, -1) and i == 0 and len(x.site) == 2:
            expected = route(y, z.seq, [(0 if k == j else 1+k-int(k > j),)
                                         for k in range(len(y.seq))])
            assert same_over_target(z, expected)
            checks.stats['left_id'] += 1
        if y.seq == (-1, 1) and j == 0 and len(y.site) == 2:
            expected = route(x, z.seq, [(len(z.seq)-1 if k == i else k-int(k > i),)
                                         for k in range(len(x.seq))])
            assert same_over_target(z, expected)
            checks.stats['right_id'] += 1
    x, y = double(1), double(-1)
    a, b = [phase(checks, 'grid', x, 1, y, 1, c, False)[0] for c in (0, 1)]
    assert not same_over_target(a, b)
    for z, want in ((a, [2, 4]), (b, [4, 2])):
        assert [sum(all(z.site[v][0] == i for v in e) for e in z.edges) for i in (0, 1)] == want
    wrong = cut(x, 1, y, 1, symmetric=True)
    assert validate(wrong) == set(wrong.site)
    checks.stats['symmetric_rejected'] += 1


def compounds(checks):
    for x, y, want in cases():
        checks.stats['compound_fixtures'] += 1
        for (l, r), c, rev in product(((x, y), (y, x)), (0, 1), (False, True)):
            z, info, log = phase(checks, 'compound', l, 0, r, 0, c, rev, policy='random')
            if want is not None:
                assert info == want
            if checks.stats['compound_fixtures'] == 4:
                assert sum(e.rule == 'fire' for e in log) == 2 and z.edges
    for c, rev in product((0, 1), (False, True)):
        x, y = connected_heads(rev)
        before = checks.stats['waiting_grew']
        z, _, log = phase(checks, 'connected-heads', x, 0, y, 0, c, rev)
        assert hits(z) == (1, 1, 2) and sum(ev.rule == 'second' for ev in log) == 1
        assert checks.stats['waiting_grew'] == before+1
    basic = list(controls())[4][:2]
    for index, (x, y) in enumerate((basic, damaged(False), damaged(True))):
        for c, rev in product((0, 1), (False, True)):
            z, _, log = phase(checks, 'damage', x, 0, y, 0, c, rev, policy='context')
            count = sum(e.rule == 'delete' for e in log)
            assert count == (1 if index == 0 else 3)
            if index:
                other, _, _ = phase(checks, 'principal-first', x, 0, y, 0, c, rev)
                assert len(other.site) == 2
                assert len(z.site) == (4 if index == 1 else 2)
                checks.stats['different_factorizations'] += int(not same_over_target(z, other))
            if index == 1:
                assert hits(z) == (1, 0, 0, 0, 0, 1, 1, 1)


def freeze(block):
    p = block.proof
    return (block.nodes, block.roots, p.seq, frozenset(p.site.items()),
            frozenset(p.mate.items()), p.edges)


def phase_in_tree(tree, blocks, pending, e, opt, checks):
    """The two socket banks and all untouched blocks are fixed for a phase."""
    xport, yport = tree.cuts[e]
    x, = [c for c in blocks if xport in c.roots]
    y, = [c for c in blocks if yport in c.roots]
    assert x is not y and e in pending
    i, j = x.roots.index(xport), y.roots.index(yport)
    others = [c for c in blocks if c is not x and c is not y]
    snapshot = tuple(map(freeze, blocks))
    left, right = x.roots[:i]+x.roots[i+1:], y.roots[:j]+y.roots[j+1:]
    expected = tuple(tuple(tree.formulas[p] for p in roots) for roots in (left, right))
    keep = tuple(p for u in others for p in u.roots)
    external = set(tree.external)
    sockets = left+right+keep
    incidence = {f: tree.cuts[f] for f in pending - {e}}
    assert len(sockets) == len(set(sockets))
    def guard(t):
        assert snapshot == tuple(map(freeze, blocks))
        if isinstance(t, Copies):
            assert t.partial.seq == expected[0]+expected[1]
        else:
            assert signature(t) == expected
        assert set(sockets) == external | {p for pair in incidence.values() for p in pair}
        for f, (a, b) in incidence.items():
            assert tree.cuts[f] == (a, b) and dual(tree.formulas[a]) == tree.formulas[b]
            assert sockets.count(a) == sockets.count(b) == 1
        checks.stats['active_interfaces'] += 1
    # Ask G8c for the independently chosen checkpoint over the same roots.
    expected_blocks, changes = tree.step(blocks, pending, e, opt, checks.stats)
    ref = expected_blocks[-1]
    assert ref.nodes == x.nodes | y.nodes and ref.roots == left+right
    z, _, path = phase(checks, 'tree-phase', x.proof, i, y.proof, j, *opt,
                       policy='random', ref=ref.proof, guard=guard)
    merged = Block(x.nodes | y.nodes, left+right, z)
    assert set(merged.records().values()) <= set(x.records().values()) | set(y.records().values())
    for h, (before, after) in changes.items():
        old = x if h in x.roots else y
        assert before == len(old.proof.fibre(old.roots.index(h)))
        assert after == len(z.fibre(merged.roots.index(h)))
    new = others + [merged]
    assert all(u is v for u, v in zip(others, expected_blocks[:-1], strict=True))
    tree.check(new, pending-{e}, checks.stats)
    return new, changes, len(path)


def schedule(tree, order, choices, checks):
    pending = set(order)
    assert pending == set(tree.cuts) and len(order) == len(pending)
    plain, renamed = tree.initial(), tree.initial(checks.rng)
    tree.check(plain, pending, checks.stats)
    tree.check(renamed, pending, checks.stats)
    n = 0
    changes = {}
    for e, opt in zip(order, choices, strict=True):
        plain, changes[e], size = phase_in_tree(tree, plain, pending, e, opt, checks)
        renamed, other, size2 = phase_in_tree(tree, renamed, pending, e, opt, checks)
        assert changes[e] == other and size == size2
        for u, v in zip(plain, renamed, strict=True):
            assert (u.nodes, u.roots) == (v.nodes, v.roots)
            assert same_over_target(u.proof, v.proof)
            checks.stats['iso_checkpoints'] += 1
        n += size
        pending.remove(e)
    assert n >= 2*len(order) and not pending
    checks.lengths['tree-run'].append(n)
    if not order:
        assert n == 0
        checks.stats['zero_paths'] += 1
    def canonical(blocks):
        u, = blocks
        roots = tree.external
        out = route(u.proof, tuple(tree.formulas[p] for p in roots),
                    [(roots.index(p),) for p in u.roots])
        assert Block(u.nodes, roots, out).records() == u.records()
        return out
    g = canonical(plain)
    assert same_over_target(g, canonical(renamed))
    return g, recognize_valid(g, checks.stats), changes


def tree_cases(checks):
    rows = {'ef': {}, 'fe': {}}
    for name, tree in [*trees(), *labelled_trees(random.Random(804))]:
        checks.stats['trees'] += 1
        for order in permutations(tree.cuts):
            checks.stats['orders'] += 1
            options = [list(product((0, 1), (False,) if isinstance(
                tree.formulas[tree.cuts[e][0]], int) else (False, True))) for e in order]
            for choices in product(*options):
                g, info, changes = schedule(tree, order, choices, checks)
                if name in ('A', 'C') and order[0] == 'e':
                    assert changes['e'][tree.cuts['f'][0]] == (1, 0 if name == 'A' else 2)
                if name == 'A':
                    assert hits(g) == (1, 1, 0, 0, 0)
                if name == 'C':
                    k = 1+choices[1][0] if order[0] == 'e' else 2
                    assert hits(g) == (2, 1, 1, 2, 2, k, k)
                    assert (info.vertices, info.joins, info.lkstar_mixes) == (8+2*k, 1, 2+k)
                if name == 'order':
                    i, j = len(g.fibre(2)), len(g.fibre(5))
                    assert not g.edges and hits(g) == (1, 1, i, i, 2, j, j)
                    previous = rows[''.join(order)].setdefault((i, j), g)
                    assert same_over_target(g, previous)
    assert set(rows['ef']) == {(1, 1), (1, 2), (2, 1), (2, 2)}
    assert set(rows['fe']) == {(1, 1), (2, 2)}
    for i, g in rows['ef'].items():
        for j, h in rows['fe'].items():
            assert same_over_target(g, h) == (i == j)
    print('Order example', {k: sorted(v) for k, v in rows.items()})


def reject_corruption(checks):
    """Test the local equations on corrupted edges without invoking G8b."""
    def reject(t, event, fake):
        try:
            check_edge(t, event, fake, Counter())
        except AssertionError:
            checks.stats['corrupt_rejected'] += 1
        else:
            raise AssertionError('corrupt edge accepted')
    x, y = damaged(False)
    l, r = slots(x, 0)[0], slots(y, 0)[0]
    events = list(run(l, r, 1, False, 'context'))
    t = events[0][1]
    reject(t, Redex((), 'right'), events[1][1])
    sibling = loss = False
    for ev, u in events[1:-1]:
        for depth, child in enumerate(ev.path):
            branch = ev.path[:depth]
            if sibling or len(walk(t, branch).children) != 2:
                continue
            where = branch+(1-child,)
            v = walk(t, where)
            # Change the sibling's rank budget without changing its sockets.
            if v.op == 'send':
                fake = v._replace(data=(v.data[0]+1,)+v.data[1:])
                reject(t, ev, replace(u, where, fake))
                sibling = True
        if not loss and ev.rule == 'delete':
            reject(t, Redex(ev.path, 'clear'), u)
            loss = True
        t = u
    assert sibling and loss
    l, r = slots(double(1), 1)[0], slots(double(-1), 1)[0]
    events = list(run(l, r, 1, False))
    t, (ev, u) = events[0][1], events[1]
    reject(t, ev, u._replace(partial=t.partial))
    # The two signs are mates but the second literal is under a default.
    # Even when the slots are unchanged, an axiom cannot bypass this link.
    w, _ = slots(paired([1, ('|', -1, 2)], [(0,), (1, 0)]), 0)
    z, _ = slots(paired([-1, 1], [(0,), (1,)]), 0)
    t = Panel('send', (0, 1, z, tuple((x, False) for x in w)))
    fake = Panel('val', (w, (Cell(1),)))
    assert signature(t) == signature(fake)
    reject(t, Redex((), 'ax'), fake)


def blank_summands(checks):
    """A separate unfinished prefix on C, as in Elementary.linked_limits."""
    x, i, y, j, _ = fixture('C', False)
    l, ids = slots(x, i)
    r, js = slots(y, j)
    view(x, i, l, ids)
    view(y, j, r, js)
    start = opening(l, r, 'chart')
    check_start(l, r, Redex((), 'chart'), start)
    begin = Redex((), 'left')
    t = advance(start, begin)
    check_edge(start, begin, t, Counter())
    split = Redex((), 'split', frozenset())
    for n in range(1, 33):
        u = advance(t, split)
        check_edge(t, split, u, Counter(), proper=False)
        assert signature(u, False) == signature(start)
        marks = u.data[-1]
        assert len(marks) == n+len(l)
        assert marks[:n] == ((Cell(l[0].f), True),)*n
        assert marks[n:] == tuple((x, k == 0) for k, x in enumerate(l))
        checks.stats['blank_splits'] += 1
        t = u
    # None of these is a possible prefix of a successful traversal.
    try:
        signature(t)
    except AssertionError:
        return
    raise AssertionError('marked blank passed the completed-path invariant')


def suite():
    checks = Checks()
    atomic(checks)
    reject_corruption(checks)
    blank_summands(checks)
    compounds(checks)
    tree_cases(checks)
    assert set(checks.hist) == RULES, RULES - checks.hist.keys()
    assert checks.stats['corrupt_rejected'] == 5
    assert checks.stats['blank_splits'] == 32
    assert checks.stats['different_factorizations'] == 4
    assert checks.stats['active_interfaces'] + checks.stats['steps'] == sum(checks.lengths['tree-phase'])
    assert checks.stats['steps'] == 9220 and len(checks.lengths['tree-run']) == 1443
    assert sum(checks.hist.values()) == checks.stats['redexes']
    assert all(checks.stats[k] for k in ('direct', 'propagated', 'independent_survivors', 'left_id',
                                        'right_id', 'no_copies', 'many_copies', 'internal_compound',
                                        'both_unhit', 'lost_last_hit', 'gained_hits', 'zero_paths',
                                        'first_default', 'waiting_default', 'second_blank'))
    checks.report()


def fixture(name, reverse):
    if name == 'grid':
        return double(1), 1, double(-1), 1, 'left'
    if name == 'heads':
        x, y = connected_heads(reverse)
    elif name in ('lossL', 'lossR', 'principal'):
        x, y = damaged(name == 'lossR')
    else:
        x, y, _ = list(controls())[['A', 'A2', 'B', 'C', 'damage'].index(name)]
    return x, 0, y, 0, 'context' if name in ('lossL', 'lossR', 'damage') else 'left'


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so the checks are active')
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--trace', choices=['grid', 'A', 'A2', 'B', 'C', 'heads', 'damage',
                                          'lossL', 'lossR', 'principal'])
    group.add_argument('--replay', type=Path, help='Replay a saved JSON sequence')
    parser.add_argument('--save', type=Path, help='Save the choices of a single trace')
    parser.add_argument('--copy', type=int, choices=(0, 1), default=1)
    parser.add_argument('--reverse', action='store_true')
    args = parser.parse_args()
    if args.replay:
        name, copy, reverse, stream = json.loads(args.replay.read_text(encoding='utf8'))
        events = list(decode(stream))
    elif args.trace:
        name, copy, reverse, events = args.trace, args.copy, args.reverse, None
    elif args.save:
        parser.error('--save requires --trace or --replay')
    else:
        suite()
        return
    x, i, y, j, policy = fixture(name, reverse)
    checks = Checks()
    g, info, log = phase(checks, name, x, i, y, j, copy, reverse, policy=policy, events=events)
    for k, (path, rule, arg) in enumerate(encode(log), 1):
        print(k, ''.join(map(str, path)) or '.', rule, '' if arg is None else arg)
    print('Residual', g.seq, 'hits', hits(g), info)
    checks.report()
    if args.save:
        payload = json.dumps([name, copy, reverse, encode(log)], indent=1)
        args.save.write_text(payload+'\n', encoding='utf8')


if __name__ == '__main__':
    main()

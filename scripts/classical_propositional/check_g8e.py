"""Bounded ordinary-LK replay and comparison with G8a--G8d. Run without -O.

Uses names for exchange. Choices are one bit per cut for the copied side
and one for principal order, uniform inside the smaller calls of that cut.
The proof of arbitrary choices is in Lean.
"""
from collections import Counter
from dataclasses import replace
from itertools import permutations, product
import random

if __package__:
    from . import lk_weak as lk, check_g8d as elementary, elementary_cut as links
    from .atomic_cut import Proof
    from .compound_cut import eliminate, route, dual, restrict, disjoint
    from .check_g8a import double, validate
    from .check_g8b import controls, fan, identity, empty
    from .check_g8c import Tree, fixtures
    from .gentzen_cut import Planner, cut, drop, fields, holes, judge, ordinary, principal
else:
    import lk_weak as lk
    import check_g8d as elementary
    import elementary_cut as links
    from atomic_cut import Proof
    from compound_cut import eliminate, route, dual, restrict, disjoint
    from check_g8a import double, validate
    from check_g8b import controls, fan, identity, empty
    from check_g8c import Tree, fixtures
    from gentzen_cut import Planner, cut, drop, fields, holes, judge, ordinary, principal


SEED = 806
LIMIT = 4096
OPTIONS = list(product((0, 1), (False, True)))
EQUATIONS = {'eta', 'factor', 'excise', 'default', 'open', 'weaken', 'permute'}
stats = Counter()
rules = Counter()
mix = Counter()
graph_stats = Counter()
checkpoints = elementary.Checks()


def formula(f):
    if isinstance(f, int):
        return lk.lit(abs(f), f > 0)
    return ('and' if f[0] == '&' else 'or', formula(f[1]), formula(f[2]))


def unformula(a):
    if a[0] == 'lit':
        return a[1] if a[2] else -a[1]
    return ('&' if a[0] == 'and' else '|', unformula(a[1]), unformula(a[2]))


def translate(p, roots):
    assert ordinary(p) and lk.well_formed(p, any_c=True)
    gamma, sites, edges = lk.hub(p)
    assert len(roots) == len(gamma) and set(roots) == gamma.keys()
    at = {z: i for i, z in enumerate(roots)}
    proof = Proof(tuple(unformula(gamma[z]) for z in roots),
                  {u: (at[z], *path) for u, (z, path) in sites.items()},
                  {(w, b): (w, 1-b) for w, b in sites}, frozenset(edges))
    assert validate(proof) is None
    return proof


def bijection(x, y):
    """Return a certificate on vertices, or None. Check mate incidence
    and adjacency in both directions, including identical target sites."""
    if x.seq != y.seq or len(x.site) != len(y.site) or len(x.edges) != len(y.edges):
        return None

    def profile(g, u):
        return g.site[u], g.site[g.mate[u]], sum(u in a for a in g.edges)

    options = {u: [v for v in y.site if profile(x, u) == profile(y, v)] for u in x.site}
    order = sorted(options, key=lambda u: len(options[u]))

    def visit(m):
        if len(m) == len(order):
            return m if x.rename(m) == y else None
        u = next(t for t in order if t not in m)
        for v in options[u]:
            if v in m.values() or y.mate[v] in m.values():
                continue
            plus = {u: v, x.mate[u]: y.mate[v]}
            if all((frozenset((a, i)) in x.edges) == (frozenset((b, j)) in y.edges)
                   for a, b in plus.items() for i, j in m.items()):
                found = visit(m | plus)
                if found is not None:
                    return found
        return None
    return visit({})


def compare(x, y):
    m = bijection(x, y)
    assert m is not None, ('different CPs', x.seq, y.seq, len(x.site), len(y.site))
    assert m.keys() == x.site.keys() and set(m.values()) == y.site.keys()
    assert all(x.site[u] == y.site[v] and m[x.mate[u]] == y.mate[v] for u, v in m.items())
    assert {frozenset(m[u] for u in e) for e in x.edges} == y.edges
    assert x.rename(m) == y
    stats['bijections'] += 1


def both_inclusions(name, syntax, graphs):
    def distinct(seq):
        out = []
        for p in seq:
            if not any(bijection(x, p) is not None for x in out):
                out.append(p)
        return out

    a, b = distinct(syntax), distinct(graphs)
    for tag, src, dst in [('projection', a, b), ('lifting', b, a)]:
        for x in src:
            witness = next((y for y in dst if bijection(x, y) is not None), None)
            assert witness is not None, (name, tag)
            compare(x, witness)
            stats[tag] += 1
    assert len(a) == len(b) > 0
    return a


def audit_rule(ev):
    u, v, rule, req = ev.before, ev.after, ev.rule, ev.request
    assert judge(u) == judge(v)
    n, m = holes(u, 'cut'), holes(v, 'cut')
    if req:
        assert ordinary(req.p) and ordinary(req.q)
        assert u == req.term() and n == len(req.marks)
        tag, target, children, _ = req.layer()
        assert rule == tag and target == v
        assert all(lk.at(v, path) == sub.term() for path, sub in children)
        assert m == n + {'identity': -1, 'split': 1}.get(rule, 0)
        assert ev.directed == bool(n)
        # Fresh bank copies never reuse the identifiers of the receiver.
        if rule in ('mix', 'and', 'focus'):
            assert len(children) == 2
            left, right = children[0][1], children[1][1]
            assert set(lk.ids(left.q)).isdisjoint(lk.ids(right.q))
            assert left.marks.isdisjoint(right.marks)
            expected = req.marks - ({req.p[1]} if rule == 'focus' else set())
            assert left.marks | right.marks == expected
            banks = 3 if rule == 'focus' else 2
            assert holes(v, 'C') - sum(holes(t.term(), 'C') for _, t in children) == (
                (banks-1)*(len(lk.conclusion(req.q))-1) +
                (holes(req.q, 'C') if rule == 'focus' else 0))
        if rule == 'split':
            assert req.p[0] == 'C' and req.p[1] in req.marks
            assert children[0][1].marks == (req.marks - {req.p[1]}) | set(lk.inputs(req.p))
        if rule == 'identity':
            assert req.p[0] == 'ax' and n == 1
    elif rule in EQUATIONS:
        assert ordinary(u) and ordinary(v) and not ev.directed
        if rule == 'permute':
            assert u[0] == 'mix' and u[1][0] == 'and'
            assert v == u[1][:-1] + (('mix', u[1][-1], u[2]),)
        assert lk.cp_iso(u, v)
        order = tuple(judge(u))
        compare(translate(u, order), translate(v, order))
    elif rule in ('dropL', 'dropR'):
        assert n == 1 and m == 0 and ev.directed and v == drop(u, rule == 'dropR')
    elif rule == 'turn':
        _, i, p, j, q = u
        assert u[0] == 'cut' and v == cut(j, q, i, p) and not ev.directed
    else:
        assert rule in ('first', 'second') and ev.directed and (n, m) == (1, 2)
        assert v == principal(u, rule == 'second')
        orig = lk.fsize(judge(u[2])[u[1]])
        assert all(lk.fsize(judge(t[2])[t[1]]) < orig for t in (v, v[4]))


def replay(plan, *, outside=None):
    state = plan.start
    conclusion = judge(state)
    assert len(plan.events) <= LIMIT
    for ev in plan.events:
        cursor = state
        for k in ev.path:
            assert k in fields(cursor)
            cursor = cursor[k]
        assert cursor == ev.before
        audit_rule(ev)
        nxt = lk.replace(state, ev.path, ev.after)
        assert judge(nxt) == conclusion
        a, b = holes(state, 'mix'), holes(nxt, 'mix')
        mix['increased' if a < b else 'decreased' if a > b else 'unchanged'] += 1
        rules[ev.rule] += 1
        stats['directed' if ev.directed else 'equations' if ev.rule in EQUATIONS else 'admin'] += 1
        state = nxt
    assert state == plan.tree and ordinary(state)
    assert lk.conclusion(state, any_c=True) == conclusion
    stats['max_length'] = max(stats['max_length'], len(plan.events))
    stats['steps'] += len(plan.events)
    for start, result, lo, hi, copy, rev in plan.completed:
        assert any(ev.directed for ev in plan.events[lo:hi])
        _, i, p, j, q = start
        a, b = tuple(lk.conclusion(p)), tuple(lk.conclusion(q))
        goal = tuple(k for k in a if k != i) + tuple(k for k in b if k != j)
        if outside is not None and start == outside[0]:
            # The selected G8b Mix factor has its own independent calculation.
            _, roots, z = outside
            graph = route(z, [z.seq[roots.index(k)] for k in goal],
                          [(goal.index(k),) for k in roots])
        else:
            graph = eliminate(translate(p, a), a.index(i), translate(q, b), b.index(j),
                              copy=copy, reverse=rev)
        compare(translate(result, goal), graph)
        stats['completed_cuts'] += 1


new = lk.Fresh('local')


def ax(f, i=0, j=1):
    return ('ax', i, j, formula(f))


def two(p, a):
    return ('mix', ax(p), ax(a, 2, 3))


def tensor(p, q, head=0, l=1, r=2):
    i, j = new(), new()
    return ('and', head, i, ax(p, i, l), j, ax(q, j, r))


def par(p, q, mode='both'):
    i, j, x, y = new(), new(), new(), new()
    if mode == 'left':
        return ('or0', 0, i, formula(q), ax(p, i, 1))
    if mode == 'right':
        return ('or1', 0, formula(p), j, ax(q, j, 1))
    if mode == 'contract':
        # Contract two different defaults on a disjunction.
        l = ('or0', x, i, formula(q), ax(p, i, 1))
        r = ('or1', y, formula(p), j, ax(q, j, 2))
        return ('C', 0, x, y, ('mix', l, r))
    return ('or2', 0, i, j, ('mix', ax(p, i, 1), ax(q, j, 2)))


def grid(p):
    i, j = new(), new()
    return ('C', 1, i, j, tensor(-p, -p, 0, i, j))


def linked():
    i, j, u, v = new(), new(), new(), new()
    return ('C', 0, i, j, ('and', 1, u, tensor(1, 2, i, u, 2),
                           v, tensor(1, 2, j, v, 3)))


def damaged():
    u, v = new(), new()
    return ('and', 2, u, tensor(1, 2, 0, 1, u), v, ax(3, v, 3))


def hidden():
    u, v = new(), new()
    return ('and', 3, u, ('W', u, formula(2), ax(3, 1, 2)), v, ax(-1, v, 0))


def blank(f):
    return ('W', 0, formula(f), ax(3, 1, 2))


def order_left():
    i, j = new(), new()
    return ('C', 0, i, j, ('mix', ax(1, i, 1), ax(1, j, 2)))


def freshen(p, vertex):
    c = lk.conclusion(p)
    remap = {z: (vertex, z) if z in c else ('internal', vertex, z) for z in lk.ids(p)}
    d = lk.rename(p, remap)
    assert lk.conclusion(d) == {(vertex, z): a for z, a in c.items()}
    compare(translate(p, tuple(c)), translate(d, tuple((vertex, z) for z in c)))
    return d


def singles():
    f = ('&', 1, 2)
    (a, b, c, d, loss) = [(x, y) for x, y, _ in controls()]
    yield 'grid', grid(1), 1, grid(-1), 1, (double(1), double(-1))
    yield 'A', tensor(1, 2), 0, par(-1, -2, 'left'), 0, a
    yield 'A2', tensor(1, 2), 0, par(-1, -2, 'right'), 0, b
    yield 'B', ('mix', tensor(1, -1), ax(3, 3, 4)), 0, (
        'or2', 0, (i := new()), (j := new()), ax(-1, i, j)), 0, c
    yield 'C', linked(), 0, par(-1, -2), 0, d
    yield 'damage', damaged(), 0, par(-1, -2, 'left'), 0, loss
    yield 'identity', ax(f), 0, par(-1, -2), 0, (identity(f), fan(dual(f)))
    yield 'disjC', par(-1, -2, 'contract'), 0, tensor(1, 2), 0, (fan(dual(f)), fan(f))
    yield 'hidden', hidden(), 0, ax(-1), 0, None
    yield 'blanks', blank(f), 0, blank(dual(f)), 0, (empty(f), empty(dual(f)))
    yield 'repeated', order_left(), 0, two(-1, 3), 0, None
    yield 'idL', ax(1), 0, grid(-1), 1, None
    yield 'idR', grid(1), 1, ax(-1), 0, None
    yield 'nested', ax(('&', ('|', 1, -2), 3)), 0, ax(('|', ('&', -1, 2), -3)), 0, None


def negative_control(one, other):
    assert judge(one) == judge(other) and ordinary(one) and ordinary(other)
    assert not lk.cp_iso(one, other)
    roots = tuple(lk.conclusion(one))
    assert bijection(translate(one, roots), translate(other, roots)) is None
    fake = Planner(one)
    fake.put((), 'factor', other)
    try:
        audit_rule(fake.events[0])
    except AssertionError:
        stats['wrong_CP_rejected'] += 1
        return
    raise AssertionError('accepted a target-only equation')


def standalone():
    for label, p, i, q, j, ref in singles():
        a, b = tuple(range(len(judge(p)))), tuple(range(len(judge(q))))
        x, y = translate(p, a), translate(q, b)
        if ref:
            compare(x, ref[0])
            compare(y, ref[1])
        if label == 'hidden':
            assert i in lk.dead(p) and any(z == i for z, _ in lk.lax(p)[1].values())
            assert p[0] != 'W' and not x.fibre(i)
        p, q = freshen(p, 0), freshen(q, 1)
        roots = tuple((0, n) for n in a if n != i) + tuple((1, n) for n in b if n != j)
        syntax, graphs, results = [], [], {}
        for copy, rev in OPTIONS:
            plan = Planner(cut((0, i), p, (1, j), q))
            r = plan.phase((), copy, rev)
            replay(plan)
            ans = translate(r, roots)
            ref = eliminate(x, i, y, j, copy=copy, reverse=rev)
            compare(ans, ref)
            z, _, _ = elementary.phase(checkpoints, label, x, i, y, j, copy, rev, ref=ref)
            compare(ans, z)
            syntax.append(ans)
            graphs.append(ref)
            results[copy] = r
            stats['single_runs'] += 1
            if label == 'B':
                assert holes(r, 'mix') > 0
            if label == 'grid':
                assert len(ans.site) == 8
            if label == 'hidden':
                assert any(a.rule == 'excise' for a in plan.events)
        classes = both_inclusions(label, syntax, graphs)
        print('single', label, len(classes), 'classes', sorted(len(t.site) for t in classes))
        if label == 'grid':
            assert len(classes) == 2
            negative_control(results[0], results[1])
            actual = next(ev for ev in plan.events if ev.rule == 'split')
            try:
                audit_rule(replace(actual, after=actual.before))
            except AssertionError:
                stats['wrong_split_rejected'] += 1
            else:
                raise AssertionError('accepted a contraction without two cuts')


def assemble(d, terms, order):
    """Insert e last on the union of its two earlier components."""
    parts = [({v}, p) for v, p in enumerate(terms)]
    for e in order:
        a, b = d.cuts[e]
        x, = (row for row in parts if a[0] in row[0])
        y, = (row for row in parts if b[0] in row[0])
        assert x is not y
        parts.remove(x)
        parts.remove(y)
        parts.append((x[0] | y[0], cut(a, x[1], b, y[1])))
    (_, tree), = parts
    assert holes(tree, 'cut') == len(d.cuts)
    assert judge(tree) == {z: formula(d.formulas[z]) for z in d.external}
    return tree


def frontier(p, path=()):
    if p[0] != 'cut':
        assert ordinary(p)
        yield None, path, p
        return
    yield (p[1], p[3]), path, p
    for k in (2, 4):
        yield from frontier(p[k], path + (k,))


def checkpoint(d, blocks, pending, p):
    current = list(frontier(p))
    assert Counter(e for e, _, _ in current if e) == Counter(d.cuts[e] for e in pending)
    leaves = [u for e, _, u in current if not e]
    assert len(leaves) == len(blocks) == len(pending)+1
    for b in blocks:
        u, = (x for x in leaves if set(judge(x)) == set(b.roots))
        compare(translate(u, b.roots), b.proof)
        stats['component_checks'] += 1
    stats['checkpoints'] += 1
    return {e: path for e, path, _ in current if e}


def schedule(label, d, supplied, order, options, rng):
    pending = set(d.cuts)
    blocks = d.initial(rng)
    d.check(blocks, pending, graph_stats)
    plan = Planner(assemble(d, supplied, order))
    leaves = [p for k, _, p in frontier(plan.tree) if k is None]
    assert Counter(leaves) == Counter(supplied)
    places = checkpoint(d, blocks, pending, plan.tree)
    for e, (copy, rev) in zip(order, options, strict=True):
        a, b = d.cuts[e]
        x, = (k for k in blocks if a in k.roots)
        y, = (k for k in blocks if b in k.roots)
        i, j = x.roots.index(a), y.roots.index(b)
        entry = places[a, b]
        actual = plan.phase(entry, copy, rev)
        blocks, changes = d.step(blocks, pending, e, (copy, rev), graph_stats)
        pending.remove(e)
        z = blocks[-1]
        gr, _, _ = elementary.phase(checkpoints, label, x.proof, i, y.proof, j,
                                    copy, rev, ref=z.proof)
        compare(translate(actual, z.roots), gr)
        places = checkpoint(d, blocks, pending, plan.tree)
        if e == 'e' and 'f' in pending:
            if label == 'A':
                assert changes[(0, 2)] == (1, 0)
            if label == 'C':
                assert changes[(1, 2)] == (1, 2)
        stats['scheduled_edges'] += 1
    assert not places and not pending
    replay(plan)
    out, = blocks
    graph = route(out.proof, tuple(d.formulas[z] for z in d.external),
                  [(d.external.index(z),) for z in out.roots])
    result = translate(plan.tree, d.external)
    compare(result, graph)
    stats['tree_runs'] += 1
    return result, graph


def trees():
    rng = random.Random(SEED)
    cases = dict(fixtures())
    A, C = tensor(1, 2), linked()
    f = ('&', 1, 2)
    center = ('W', 4, formula(2), ('mix', ax(1), ax(1, 2, 3)))
    examples = {
        'A': (A, par(-1, -2, 'left'), two(2, 3)),
        'C': (C, par(-1, -2), two(-2, 3)),
        'order': (order_left(), two(-1, 3), two(-1, 4)),
        'internal': (tensor(1, 2), par(-1, -2), two(1, 3), two(-2, 4)),
        'empty': (blank(f), blank(dual(f)), two(-3, 4), two(3, 4)),
        'branch': (center, two(-1, 3), two(-1, 3),
                   ('W', 0, formula(-2), ax(4, 1, 2)), two(-1, 4)),
        'zero': (ax(1),),
    }
    cases['zero'] = Tree([identity(1)], {})
    for label, inputs in examples.items():
        d = cases[label]
        pages = [freshen(p, v) for v, p in enumerate(inputs)]
        runs, orders = 0, 0
        for order in permutations(d.cuts):
            seqs, gs = [], []
            opts = [OPTIONS if not isinstance(d.formulas[d.cuts[e][0]], int)
                    else [(0, False), (1, False)] for e in order]
            for choices in product(*opts):
                result, graph = schedule(label, d, pages, order, choices, rng)
                seqs.append(result)
                gs.append(graph)
                runs += 1
            classes = both_inclusions((label, order), seqs, gs)
            if label == 'order':
                counts = {(len(t.fibre(2)), len(t.fibre(5))) for t in classes}
                expected = {(1, 1), (2, 2)}
                if order == ('e', 'f'):
                    expected |= {(1, 2), (2, 1)}
                assert counts == expected and len(classes) == len(expected)
                print('order', order, sorted(counts), sorted(len(t.site) for t in classes))
            if label == 'C' and order[0] == 'e':
                assert {len(t.site) for t in classes} == {10, 12}
            if label == 'A' and order[0] == 'e':
                assert all(len(t.site) == 2 and len(t.seq) == 5 for t in classes)
            orders += 1
        print('tree', label, orders, 'orders', runs, 'runs')
        stats['orders'] += orders


def outside_mix():
    """A, f then e. Take the independent pair on the outside of the
    tensor. Supply the corresponding G8b split and G8d mix redex explicitly.
    With the other factorization this component is erased with the right input.
    """
    d = dict(fixtures())['A']
    supplied = [freshen(p, v) for v, p in enumerate((
        tensor(1, 2), par(-1, -2, 'left'), two(2, 3)))]
    seqs, graphs = [], []
    for copy, rev in OPTIONS:
        parts = d.initial()
        plan = Planner(assemble(d, supplied, ('f', 'e')), sink_mix=False)
        places = checkpoint(d, parts, {'e', 'f'}, plan.tree)
        plan.phase(places[d.cuts['f']], 0, False)
        f0, f1, f2 = parts
        parts, _ = d.step(parts, {'f', 'e'}, 'f', (0, False), graph_stats)
        assert checkpoint(d, parts, {'e'}, plan.tree) == {d.cuts['e']: ()}
        y, x = parts
        first, _, _ = elementary.phase(checkpoints, 'outside-f', f0.proof, 2, f2.proof, 0,
                                        0, False, ref=x.proof)
        compare(translate(plan.tree[2], x.roots), first)
        assert y == f1
        assert x.roots == ((0, 0), (0, 1), (2, 1), (2, 2), (2, 3))
        assert y.roots == ((1, 0), (1, 1))
        _, i, _, j, _ = start = plan.tree
        assert (i, j) == d.cuts['e']
        active = {u for u, s in x.proof.site.items() if s[0] < 3}
        left = restrict(x.proof, active)._replace(seq=x.proof.seq[:3])
        right = route(restrict(x.proof, x.proof.site.keys() - active),
                      x.proof.seq[3:], [(), (), (), (0,), (1,)])
        compare(disjoint(left, right), x.proof)
        # G8b, Mix case. The idle side weakens in the opposite context,
        # so contraction of the two banks just routes the active sites.
        sub = eliminate(left, 0, y.proof, 0, copy=copy, reverse=rev)
        target = x.proof.seq[1:] + y.proof.seq[1:]
        z = route(disjoint(sub, right), target, [(0,), (1,), (4,), (2,), (3,)])
        assert validate(z) is None and len(z.site) == 4
        # G8d. After the first split the usual scheduler suffices.
        l, _ = links.slots(x.proof, 0)
        r, _ = links.slots(y.proof, 0)
        events = [links.Redex((), 'chart')]
        t = links.opening(l, r, 'chart')
        for step in (links.Redex((), 'left'), links.Redex((), 'mix', 3)):
            t = links.advance(t, step)
            events.append(step)
        while (step := links.choose(t, copy, rev)) is not None:
            assert len(events) <= elementary.LIMIT
            t = links.advance(t, step)
            events.append(step)
        events.append(links.Redex((), 'finish'))
        g, _, _ = elementary.phase(checkpoints, 'outside', x.proof, 0, y.proof, 0,
                                   copy, rev, ref=z, events=events)
        answer = plan.phase((), copy, rev)
        assert all(ev.rule != 'permute' for ev in plan.events)
        roots = x.roots[1:] + y.roots[1:]
        replay(plan, outside=(start, roots, z))
        compare(translate(answer, roots), g)
        block = elementary.Block(x.nodes | y.nodes, roots, z)
        d.check([block], set(), graph_stats)
        assert not checkpoint(d, [block], set(), answer)
        final = route(z, tuple(d.formulas[k] for k in d.external),
                      [(d.external.index(k),) for k in roots])
        assert not holes(answer, 'cut')
        result = translate(answer, d.external)
        compare(result, final)
        seqs.append(result)
        graphs.append(final)
        stats['scheduled_edges'] += 2
        stats['outside_runs'] += 1
    assert len(both_inclusions('outside', seqs, graphs)) == 1
    print('tree A outside Mix, f then e, 4 runs, 4 vertices')


def suite():
    assert __debug__, 'Run without -O'
    standalone()
    trees()
    outside_mix()
    assert graph_stats['internal_compound'] and graph_stats['lost_last_hit']
    assert graph_stats['gained_hits'] and graph_stats['both_unhit']
    assert all(rules[k] for k in ('eta', 'factor', 'default', 'excise', 'identity', 'turn',
                                  'split', 'focus', 'first', 'second', 'dropL', 'dropR'))
    assert stats['wrong_CP_rejected'] == stats['wrong_split_rejected'] == 1
    assert stats['projection'] == stats['lifting'] and rules['permute']
    assert checkpoints.stats['phases'] == stats['scheduled_edges'] + stats['single_runs']
    assert sum(mix.values()) == sum(rules.values()) == stats['steps']
    assert mix['increased'] and mix['decreased']
    print('Seed', SEED, 'full-tree rewrite limit', LIMIT)
    print('Rules', dict(sorted(rules.items())))
    print('Mix changes', dict(mix))
    print('Internal compound cuts', graph_stats['internal_compound'],
          'G8d phases', checkpoints.stats['phases'], 'redexes', checkpoints.stats['redexes'])
    print('Checks', dict(stats), 'mismatches 0')


if __name__ == '__main__':
    suite()

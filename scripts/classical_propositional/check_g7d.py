"""G7d reproducible traces, local conversions and bounded checks."""
from collections import Counter
from itertools import product

if __package__:
    from . import g7d_weak as m
    from .check_g7c import singletons, graph_inputs
else:
    import g7d_weak as m
    from check_g7c import singletons, graph_inputs

T, F, TT = m.T, m.F, ('&', m.T, m.T)
check, key = m.check, m.cp_key


def rejects(f, tag):
    try:
        f()
    except AssertionError as e:
        check(e.args[0][0] == tag, 'wrong rejection', tag, e)
        return
    raise AssertionError(('expected rejection', tag))


def copy(a, b, full=False):
    """One TT block, or a fan whose second input uses two copies."""
    if full:
        return ('and', a, b+'l', ('one', b+'l'), b+'r',
                ('C', b+'r', b+'u', b+'v', ('mix', ('one', b+'u'), ('one', b+'v'))))
    return ('and', a, b+'l', ('one', b+'l'), b+'r', ('one', b+'r'))


def blank(x, p, q):
    return ('and', x, 'i', ('W', 'i', T, p), 'j', ('W', 'j', T, q))


def cases():
    """Named ordinary endpoints. Last three fields give the expected
    narrow typing, Mix-free image in full LK, and number of colours."""
    d = ('C', 'x', 'a', 'b', ('mix', ('one', 'a'), ('one', 'b')))
    yield 'double', d, False, False, 2
    for a, b in (('a', 'b'), ('b', 'a')):
        yield 'live-'+a, ('C', 'x', 'a', 'b', ('W', b, T, ('one', a))), False, True, 1
    yield 'bot', ('C', 'x', 'a', 'b', ('W', 'a', F, ('W', 'b', F, ('one', 'y')))), False, True, 1
    for n, a in (('id-top', T), ('id-bot', F), ('id-pair', 1), ('id-TT', TT),
                 ('nested', ('|', ('&', T, ('|', 1, F)), ('&', F, T)))):
        yield n, ('ax', 'x', 'y', a), isinstance(a, int), True, 4 if n == 'nested' else (
            2 if a == TT else 1)
    yield 'repeated', ('mix', ('one', 'x'), ('one', 'y')), True, False, 2
    yield 'dead', ('and', 'x', 'a', ('W', 'a', F, ('one', 'y')), 'b', ('one', 'b')), True, True, 1
    yield 'cascade', ('and', 'x', 'a', ('W', 'a', T, ('one', 'y')), 'b',
                      ('and', 'b', 'c', ('ax', 'c', 'e', 1), 'd', ('one', 'd'))), True, True, 1
    yield 'unused', ('W', 'z', TT, ('one', 'x')), True, True, 1
    yield 'unused-mix', ('W', 'z', TT, ('mix', ('one', 'x'), ('one', 'y'))), True, True, 2
    yield 'unused-zero', blank('z', ('one', 'x'), ('one', 'y')), True, True, 2
    yield 'hidden-mix', ('or0', 'w', 'x', TT, ('mix', ('one', 'x'), ('one', 'y'))), True, True, 2
    yield 'hidden-zero', ('or2', 'w', 'x', 'z', blank('z', ('one', 'x'), ('one', 'y'))), True, True, 2
    yield 'D', ('C', 'x', 'a', 'b', ('or2', 'a', 'i', 'j', ('or2', 'b', 'k', 'l',
                ('W', 'j', F, ('W', 'l', F, ('mix', ('one', 'i'), ('one', 'k'))))))), False, False, 2
    yield 'fan', copy('x', 'd', True), False, True, 3
    yield 'fan-zero', ('C', 'x', 's', 'a', ('and', 'a', 'l', ('one', 'l'), 'r',
                        ('C', 'r', 'u', 'v', blank('s', ('one', 'u'), ('one', 'v'))))), False, True, 3
    yield 'edges', ('C', 'x', 'a', 'b', ('mix', copy('a', 'a'), copy('b', 'b'))), True, True, 4
    yield 'edges-zero', ('C', 'x', 's', 'c', ('C', 'c', 'a', 'b',
                          blank('s', copy('a', 'a'), copy('b', 'b')))), True, True, 4


def ordinary(p, *, full, mix):
    t = m.trace(p, full=full, mix=mix)
    seq, _ = m.target(t.ctx)
    v = t.hub(exhaustive=True)
    check(m.image(seq, v, full=full, mix=mix), 'witness rejected', p)
    return seq, v


def examples():
    stats, proofs, results = Counter(), {}, {}
    for name, p, narrow_syntax, no_mix_image, count in cases():
        proofs[name] = p
        actual_mix = any(t[0] == 'mix' for _, t in m.positions(p))
        seq, v = ordinary(p, full=True, mix=actual_mix)
        results[name] = seq, key(v)
        check(len(v[1]) == count, 'colour count', name, count, v)
        stats['forced sets'] += m.check_prune(p, full=not narrow_syntax)
        stats['proofs'] += 1
        if narrow_syntax:
            ordinary(p, full=False, mix=actual_mix)
        else:
            rejects(lambda: m.trace(p, full=False), 'identity' if p[0] == 'ax' else 'contraction')
        if actual_mix:
            rejects(lambda: m.trace(p, mix=False), 'Mix')
        else:
            stats['zero Mix'] += 1
        for full, mix in product([False, True], repeat=2):
            narrow_image = name not in {'double', 'D', 'fan', 'fan-zero'}
            expected = (full or narrow_image) and (mix or no_mix_image)
            check(m.image(seq, v, full=full, mix=mix) == expected, 'decision', name, full, mix)
            stats['decisions'] += 1
    for a, b in [('live-a', 'live-b'), ('unused-mix', 'unused-zero'),
                 ('hidden-mix', 'hidden-zero'), ('fan', 'fan-zero'), ('edges', 'edges-zero')]:
        check(results[a] == results[b], 'zero-Mix witness', a, b)
    for name, seq, raw in [
            ('double', (T,), singletons([(0,), (0,)])),
            ('fan', (TT,), singletons([(0, 0), (0, 1), (0, 1)], [(0, 1), (0, 2)])),
            ('edges', (TT,), singletons([(0, 0), (0, 1)] * 2, [(0, 1), (2, 3)])),
            ('repeated', (T, T), singletons([(0,), (1,)])),
            ('live-a', (T,), singletons([(0,)])),
            ('bot', (F, T), singletons([(1,)])),
            ('D', (('|', T, F),), singletons([(0, 0), (0, 0)]))]:
        m.validate(m.graph_of(seq), raw)
        check(results[name] == (seq, key(raw)), 'fixed target', name)
    check(m.prune(proofs['id-top'], ['y']) == ('one', 'x'), 'blank identity port')
    check(m.prune(proofs['id-top'], ['x']) is None, 'live identity port')
    check(m.prune(proofs['id-bot'], ['x']) == ('one', 'y'), 'reversed identity')
    check(len(m.trace(proofs['id-TT']).hub(['y'])[0]) == 2, 'blank compound port')
    check(m.prune(proofs['cascade']) == ('one', 'y'), 'tensor propagated loss')
    check(m.prune(proofs['dead']) == ('one', 'y'), 'lost singleton')
    check(m.prune(proofs['unused-zero'])[0] == 'mix', 'Mix cost can rise on collection')
    return proofs, stats


def formulas(n):
    if n == 1:
        yield from (T, F, 1, -1)
    for i in range(1, n):
        yield from product(('&', '|'), formulas(i), formulas(n-i))


def paths(proofs):
    stats = Counter()

    def run(p, path, name, *, full=True, mix=True):
        q = m.step(p, path, name, fresh, full=full, mix=mix)
        stats[name] += 1
        return q

    fresh = m.w.Fresh('edge')
    for name in ('live-a', 'live-b', 'bot'):
        p = run(proofs[name], (), 'O2', mix=False)
        check(p == m.restored(m.conclusion(p), m.prune(p)), 'collected form')
    p = run(proofs['dead'], (), 'M1', full=False, mix=False)
    p = run(p, (5,), 'truth', full=False, mix=False)
    p = run(p, (), 'O4', full=False)
    p = run(p, (3,), 'M5', full=False)
    check(p == ('W', 'x', ('&', F, T), ('one', 'y')), 'dead tensor')
    run(('mark', 'x', p), (), 'M3', full=False, mix=False)
    q = run(proofs['hidden-zero'], (4,), 'O4', full=False)
    check(run(q, (), 'O3', full=False) == proofs['hidden-mix'], 'unhit branch')
    q = run(proofs['edges-zero'], (4, 4), 'O4', full=False)
    q = run(q, (4,), 'wun', full=False)
    check(run(q, (), 'O2', full=False) == proofs['edges'], 'spare root')
    d = run(proofs['D'], (), 'D')
    check(m.conclusion(d) == {'x': ('|', T, F)}, 'D output')
    run(('mix', ('one', 'z'), ('mark', 'x', proofs['D'])), (2, 2), 'D')

    # Only literal identities remain after E. Exercise root, ambient and marked positions.
    for n in range(1, 4):
        for a in formulas(n):
            stats['formulas'] += 1
            p = ('ax', 'x', 'y', a)
            stats['forced sets'] += m.check_prune(p, full=True)
            raw = m.trace(p)
            if n == 1 and a in (T, F):
                x, y = ('x', 'y') if a == T else ('y', 'x')
                check(run(p, (), 'E', mix=False) == ('W', y, F, ('one', x)), 'unit E')
                run(('mark', y, p), (2,), 'E', mix=False)
            q = ('W', 'z', TT, p)
            while True:
                redex = next((path for path, r in m.positions(q)
                              if r[0] == 'ax' and not isinstance(r[3], int)), None)
                if redex is None:
                    break
                q = run(q, redex, 'E', mix=False)
            m.conclusion(q, full=False, mix=False)
            for erase in ((), ('x',), ('y',), ('x', 'y')):
                check(key(raw.hub(erase)) == key(m.trace(q[3]).hub(erase)), 'expanded identity', a)
    return stats


def profiles(a, bound):
    """Possible nonempty contributions to a root in the small test alphabet."""
    if a == TT:
        for i in range(1, bound):
            for j in range(1, bound-i+1):
                yield ((i, j),)
                for rest in profiles(a, bound-i-j):
                    yield ((i, j),) + rest
    elif a in (T, ('|', T, F)):
        yield from range(1, bound+1)
    else:
        check(a == F, 'alphabet')


def templates(seq, bound, *, full, mix):
    """Construct proof trees from counts alone, with no input graph or recognizer.
    A blank tensor for a Mix is discharged by contraction at an existing TT root.
    """
    def size(x):
        return sum(i+j for i, j in x) if isinstance(x, tuple) else x

    for plan in product(*[(0, *profiles(a, bound)) for a in seq]):
        if not 0 < sum(map(size, plan)) <= bound:
            continue
        if not full and any((any(i != 1 or j != 1 for i, j in x)
                             if isinstance(x, tuple) else x > 1) for x in plan):
            continue
        new = m.w.Fresh('id')
        spares = []

        def combine(p, q):
            if mix:
                return ('mix', p, q)
            i, j, z = new(), new(), new()
            spares.append(z)
            return ('and', z, i, ('W', i, T, p), j, ('W', j, T, q))

        def build(z, x):
            if isinstance(x, int):
                if x == 1:
                    return ('one', z)
                a, b = new(), new()
                return ('C', z, a, b, combine(('one', a), build(b, x-1)))
            a, b = new(), new()
            if len(x) == 1:
                i, j = x[0]
                return ('and', z, a, build(a, i), b, build(b, j))
            return ('C', z, a, b, combine(build(a, x[:1]), build(b, x[1:])))

        p = None
        for z, (a, x) in enumerate(zip(seq, plan)):
            if not x:
                continue
            if a == ('|', T, F):
                i = new()
                q = ('or0', z, i, F, build(i, x))
            else:
                q = build(z, x)
            p = q if p is None else combine(p, q)
        for z, x in enumerate(plan):
            if not x:
                p = ('W', z, seq[z], p)
        if spares and TT not in seq:
            continue
        for a in spares:
            z, b = seq.index(TT), new()
            p = ('C', z, a, b, m.rename(p, {z: b}))
        yield p


def compare(bound=4):
    stats = Counter()
    for seq in [(T,), (T, T), (TT,), (T, TT), (F, TT), (('|', T, F),)]:
        target = m.graph_of(seq)
        graphs = {}
        for v in graph_inputs(target, bound):
            stats['candidates'] += 1
            try:
                m.validate(target, v)
            except AssertionError as e:
                check(e.args[0][0] in ('skew lifting', 'P4', 'matching'), e)
                continue
            stats['Annals'] += 1
            graphs[key(v)] = v
        stats['classes'] += len(graphs)
        for full, mix in product([False, True], repeat=2):
            found = set()
            for p in templates(seq, bound, full=full, mix=mix):
                t = m.trace(p, full=full, mix=mix)
                check(t.ctx == dict(enumerate(seq)), 'template target')
                data = t.hub(exhaustive=True)
                m.validate(target, data)
                check(key(data) == key(t.data()), 'changed core')
                found.add(key(data))
                stats['proofs'] += 1
            expected = {k for k, v in graphs.items() if m.image(seq, v, full=full, mix=mix)}
            check(found == expected, 'class mismatch', seq, full, mix, found ^ expected)
            stats[('full' if full else 'weak') + ('+Mix' if mix else '-Mix')] += len(expected)
    return stats


def main():
    p, stats = examples()
    print('Named traces', dict(stats))
    print('Identities and contextual edges', dict(paths(p)))
    print('Six targets through four vertices', dict(compare()))


if __name__ == '__main__':
    main()

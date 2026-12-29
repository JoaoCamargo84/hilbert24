"""Run python -B scripts/classical_propositional/check_shortest.py from the repository root."""

from collections import Counter

if __package__:
    from . import lk_weak as w
    from .shortest import solve
else:
    import lk_weak as w
    from shortest import solve


def formula(a):
    if a[0] == 'lit':
        return a[1] if a[2] else -a[1]
    return ('&' if a[0] == 'and' else '|', formula(a[1]), formula(a[2]))


def from_proof(p):
    c, tips, edges = w.hub(p)
    roots = {x: i for i, x in enumerate(c)}
    wires = list(dict.fromkeys(x for x, _ in tips))
    ends = [(x, s) for x in wires for s in (0, 1)]
    idx = {v: i for i, v in enumerate(ends)}
    sites = [(roots[tips[v][0]],) + tips[v][1] for v in ends]
    return (tuple(map(formula, c.values())), tuple(zip(sites[::2], sites[1::2])),
            tuple(tuple(idx[v] for v in edge) for edge in edges))


def check_witness(result, full, mix):
    p = result.proof
    assert w.nodes(p) == result.length <= result.ceiling
    assert w.conclusion(p, any_c=full)
    assert mix or not w.count_rule(p, 'mix')
    assert full or all(q[3][0] == 'lit' for _, q in w.positions(p) if q[0] == 'ax')
    assert not any(q[0] in ('star', 'mark') for _, q in w.positions(p))


def examples():
    two = [((0,), (1,)), ((2,), (3,))]
    # The right bracketing of the G6 example in check_g6_proposal.py.
    # It is an Annals proof but fails the join test over p AND (q AND r).
    rejected = [('&', 1, ('&', 2, 3)), -1, -2, -3]
    repeated = ([((0, 0), (1,))]*2 + [((0, 1, 0), (2,))]*2 + [((0, 1, 1), (3,))])
    edges = [(0, 4), (2, 6), (0, 8), (2, 8), (4, 8), (6, 8)]
    cases = [
        ('failed join', rejected, repeated, edges, [None]*4),
        ('four literals', [1, -1, 2, -2], two, [], [3, None, 3, None]),
        ('blank conjunction', [1, -1, 2, -2, ('&', 3, 3)], two, [], [4, 5, 4, 5]),
        ('unused disjunct', [('|', 1, ('&', 3, 3)), -1, 2, -2],
         [((0, 0), (1,)), ((2,), (3,))], [], [4, 6, 4, 6]),
        ('live conjunction', [('&', 1, 2), -1, -2, 3, -3],
         [((0, 0), (1,)), ((0, 1), (2,)), ((3,), (4,))], [(0, 2)], [5, 8, 5, 8]),
        ('two nested slots', [1, -1, 2, -2, 3, -3, ('&', ('&', 4, 4), 4)],
         two + [((4,), (5,))], [], [6, 8, 6, 8]),
        ('compound identity', [('|', 1, 2), ('&', -1, -2)],
         [((0, 0), (1, 0)), ((0, 1), (1, 1))], [(1, 3)], [4, 4, 1, 1]),
    ]
    for k in range(5):
        b = 1
        for _ in range(k):
            b = ('|', b, 2)
        cases.extend([
            (f'near {k}', [1, -1, b], [((0,), (1,))], [], [2]*4),
            (f'far {k}', [1, -1, b], [((2,)+(0,)*k, (1,))], [], [k+2]*4),
        ])
    for name, seq, pairs, edges, expect in cases:
        got = []
        for full in (False, True):
            for mix in (True, False):
                result = solve(seq, pairs, edges, full=full, mix=mix)
                if result:
                    check_witness(result, full, mix)
                got.append(result.length if result else None)
        assert got == expect, (name, got, expect)
        print(name, got, flush=True)

    # Both copies of the disjunction are outputs of compound identities.
    seq = [('|', 1, 2), ('&', -1, -2), ('&', -1, -2)]
    pairs = [((0, 0), (1, 0)), ((0, 1), (1, 1)),
             ((0, 0), (2, 0)), ((0, 1), (2, 1))]
    for mix, want in [(True, 4), (False, 7)]:
        result = solve(seq, pairs, [(1, 3), (5, 7)], full=True, mix=mix)
        check_witness(result, True, mix)
        assert result.length == want and result.weak_with_mix == 10
        assert any(t[0] == 'C' and w.conclusion(t)[t[1]][0] == 'or'
                   for _, t in w.positions(result.proof))
        print('contraction on a disjunction', mix, result.length, flush=True)


def small():
    stats = Counter()
    for n, p in w.small_derivations(4, atoms=(1, 2), extra=(3,)):
        stats['inputs'] += 1
        seq, pairs, edges = from_proof(p)
        target = w.rename(p, {x: (i,) for i, x in enumerate(w.hub(p)[0])})
        known = w.nodes(w.gc(p))
        for full in (False, True):
            for mix in (True, False):
                if not mix and w.count_rule(p, 'mix'):
                    continue
                result = solve(seq, pairs, edges, full=full, mix=mix)
                assert result and result.length <= n
                check_witness(result, full, mix)
                assert w.cp_iso(target, result.proof)
                assert result.weak_with_mix == known
                if not full and mix:
                    assert result.length == known
                stats['witnesses'] += 1
    assert stats['inputs'] == 5618
    print('through four nodes', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    examples()
    small()
    print('All shortest checks passed.')

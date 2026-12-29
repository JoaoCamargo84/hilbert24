"""G7e. The cut program and its transcription in Lean on the same samples.

Run lake build ProofsWithoutSyntax.LKStarUnitEProgram and then
python -B scripts/classical_propositional/check_g7e_program.py. Every strategy of unit_cut cuts the
named families and seeded samples, with and without the duplicates of the
premises. The Lean function has to give the same vertices in the same order,
with the same names, leaves, colours and edges. The proofs are stored in
random orders, because the strategies depend on the order. The counts for
the last twin say how often a weak result changes if the last stored vertex
of every class of twins is kept instead of the first one. The same is done
along random trees of three or four proofs, with a random strategy for every
cut. Here the duplicates either stay or are removed at the start and after
every cut.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from pathlib import Path
import random
import subprocess
import tempfile

if __package__:
    from . import check_g7e as c
else:
    import check_g7e as c

u, T, F, P, proof = c.u, c.T, c.F, c.P, c.proof
SEED = 708
ROOT = Path(__file__).resolve().parents[2]

# p & T, -p, -p with two copies of p & T. The vertices 0 and 6 are twins, and
# vertex 0 is stored before the vertices 1 and 2 of the other copy.
DOUBLED = proof((('&', P, T), -P, -P), [(0, 1), (0, 0), (0, 1), (2,), (0, 0), (1,), (0, 1)],
                [(1, 3), (4, 5)], [(1, 2), (4, 6), (0, 4)])
PARTNER = proof((('|', -P, F), P), [(0, 0), (1,)], [(0, 1)])


def last(block):
    return block[-1]


def formula(f):
    if isinstance(f, tuple):
        return f'{f[0]} {formula(f[1])} {formula(f[2])}'
    return 'T' if f == T else 'F' if f == F else str(f)


def name(v):
    if isinstance(v, int):
        return str(v)
    if v[0] == 'old':
        return 'o' + name(v[1])
    if v[0] == 'new':
        return f'n({name(v[1])},{name(v[2])})'
    return 'lr'[v[0]] + name(v[1])


def text(g, edge=lambda order, v: order[v]):
    """The notation of scripts/classical_propositional/g7e_program.lean."""
    order = {v: i for i, v in enumerate(g.site)}
    vs = ' '.join(f"{name(v)}:{s[0]}:{''.join(map(str, s[1:]))}:"
                  f"{name(g.mate[v]) if v in g.mate else ''}" for v, s in g.site.items())
    es = sorted(tuple(sorted(edge(order, v) for v in e)) for e in g.edges)
    return f"{','.join(map(formula, g.seq))};{vs};{' '.join(f'{a}-{b}' for a, b in es)}"


def stored(rng, g):
    """The vertices of g with new names, in a random order."""
    names = rng.sample(range(len(g.site)), len(g.site))
    g = u.rename(g, dict(zip(g.site, names)))
    order = rng.sample(list(g.site), len(g.site))
    return u.Proof(g.seq, {v: g.site[v] for v in order}, g.mate, g.edges)


def leaves(f, path=(0,)):
    if isinstance(f, tuple):
        return leaves(f[1], path+(0,)) | leaves(f[2], path+(1,))
    return {f: path}


def linked(rng):
    """Two copies of a tensor with the leaves p, -p and T, against a random
    proof. An axiom links the -p of copy 0 with the p of copy 1. One copy has
    twins over T. One of them is stored first, and then the other copy."""
    a, b, d = rng.choice(list(permutations((P, -P, T))))
    f = rng.choice((('&', ('&', a, b), d), ('&', a, ('&', b, d))))
    twin, at = rng.randrange(2), leaves(f)
    place = {(k, a): i for i, (k, a) in enumerate(product((1-twin, twin), (P, -P, T)), 1)}
    sites = [at[T], *(at[a] for _, a in place), (1,), (2,)]
    edges = [e for k in (0, 1) for e in ((place[k, P], place[k, -P]), (place[k, P], place[k, T]),
                                         (place[k, -P], place[k, T]))]
    x = proof((f, -P, P), sites, [(place[0, P], 7), (place[0, -P], place[1, P]), (place[1, -P], 8)],
              edges + [(0, place[twin, P]), (0, place[twin, -P])])
    while True:
        y = c.prove(rng, u.dual(f))
        if 2 <= len(y.site) <= 8 and y.fibre(0):
            return x, y


def premises(cases, seed=SEED):
    rng = random.Random(seed)
    yield 'counterexample', DOUBLED, PARTNER
    yield 'counterexample', PARTNER, DOUBLED
    for _, x, y, *_ in c.named():
        yield 'named', stored(rng, x), stored(rng, y)
    for _ in range(cases):
        x, y = c.sample(rng, 9, .1)
        yield 'random', stored(rng, x), stored(rng, y)
    for _ in range(cases//4):
        x, y = linked(rng)
        y = stored(rng, y)
        yield 'linked copies', *((x, y) if rng.random() < .5 else (y, x))


def given(g):
    """A proof whose vertices are numbers, as Lean reads it."""
    return text(g, lambda _, v: v)


def runs(cases, seed=SEED):
    """The lines for Lean and the results of unit_cut."""
    stats = Counter()
    for kind, x, y in premises(cases, seed):
        for g in (x, y):
            c.full_ok(g)
        kept = u.collapse(x), u.collapse(y)
        twins = len(x.site) + len(y.site) > sum(len(g.site) for g in kept)
        stats['cuts'] += 1
        stats['cuts with twins'] += twins
        for copy, reverse in product((0, 1), repeat=2):
            weak = []
            for g, h in ((x, y), kept):
                z = u.eliminate(g, 0, h, 0, copy=copy, reverse=reverse)
                weak.append(text(u.collapse(z)))
                stats['runs'] += 1
                stats['vertices'] += len(z.site)
                yield (f'0#{given(g)}#{given(h)}#cut {copy} {reverse} 0 0',
                       f'{text(z)}#{weak[-1]}', stats)
            # `standard_weak_collapse` proves this for every input.
            assert weak[0] == weak[1], (x, y, copy, reverse)
            if twins:
                g, h = (u.collapse(p, pick=last) for p in (x, y))
                other = u.eliminate(g, 0, h, 0, copy=copy, reverse=reverse)
                stats[f'{kind}, with twins'] += 1
                stats[f'{kind}, changed by the last twin'] += not u.isomorphic(
                    u.collapse(z), u.collapse(other))


def trees(cases, seed=SEED+1):
    """Lines and results for random trees with random orders of the cuts."""
    rng, stats = random.Random(seed), Counter()
    for _ in range(cases):
        n = rng.randrange(3, 5)
        tree = c.decorate(rng, n, list(c.prufer(n, [rng.randrange(n) for _ in range(n-2)])))
        tree.proofs = tuple(stored(rng, g) for g in tree.proofs)
        order = [(e, rng.randrange(2), rng.randrange(2))
                 for e in rng.sample(list(tree.cuts), len(tree.cuts))]
        results = []
        for change in (lambda g: g, u.collapse):
            lines = {roots: given(g) for roots, g in tree.start()}
            blocks = tree.start(change)
            for e, copy, reverse in order:
                ports = tree.cuts[e]
                (k, _), (m, _) = (next(b for b in blocks if r in b[0]) for r in ports)
                blocks = tree.step(blocks, e, lambda *cut: change(
                    u.eliminate(*cut, copy=copy, reverse=reverse)))
                lines[blocks[-1][0]] = (f'{lines[k]}#{lines[m]}#cut {copy} {reverse} '
                                        f'{k.index(ports[0])} {m.index(ports[1])}')
            (roots, z), = blocks
            results.append((len(z.site), text(u.collapse(z))))
            stats['vertices in trees'] += len(z.site)
            yield (f'{int(change is u.collapse)}#{lines[roots]}', f'{text(z)}#{results[-1][1]}',
                   stats)
        # `Plan.weak_plain` proves this for every input.
        assert results[0][1] == results[1][1], (tree.proofs, order)
        stats['trees'] += 1
        stats['cuts in trees'] += len(order)
        stats['trees with duplicates at the end'] += results[0][0] > results[1][0]


def lean(lines, folder, part):
    file = Path(folder) / f'part{part}.txt'
    file.write_text('\n'.join(lines), encoding='utf-8', newline='\n')
    out = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/classical_propositional/g7e_program.lean', str(file)],
                         cwd=ROOT, capture_output=True, text=True, encoding='utf-8')
    assert out.returncode == 0, out.stdout[-2000:] + out.stderr[-2000:]
    return out.stdout.split('\n')[:-1]


def compare(cases=600, forests=120, parts=2, seed=SEED):
    """Run Lean on the lines, in several processes, and compare its answers."""
    lines, results, stats = zip(*runs(cases, seed), *trees(forests, seed+1))
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(parts) as pool:
        answers = list(pool.map(lambda k: lean(lines[k::parts], folder, k), range(parts)))
    for k, answer in enumerate(answers):
        for line, expected, found in zip(lines[k::parts], results[k::parts], answer, strict=True):
            assert expected == found, f'{line}\npython {expected}\nlean   {found}'
    return stats[0] + stats[-1]


if __name__ == '__main__':
    print('Seed', SEED)
    print('The same results in Python and in Lean')
    for key, count in compare().items():
        print(f'  {key}: {count}')

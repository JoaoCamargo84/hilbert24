"""Bounded G8c tests with actual edge names and residual occurrence tracking.

Run with python -B scripts/classical_propositional/check_g8c.py. Each local address is a slot index,
so different vertices routinely reuse addresses. Every run is repeated on
a vertex-renamed input. Graph validation precedes G6 recognition.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
import random

if __package__:
    from .atomic_cut import Proof
    from .check_g8a import paired, target, validate
    from .check_g8b import controls, empty, fan, identity, same_over_target
    from .check_g8c_pilot import extra_pair, hits
    from .compound_cut import dual, eliminate, route
    from .g6_image import recognize_mix
else:
    from atomic_cut import Proof
    from check_g8a import paired, target, validate
    from check_g8b import controls, empty, fan, identity, same_over_target
    from check_g8c_pilot import extra_pair, hits
    from compound_cut import dual, eliminate, route
    from g6_image import recognize_mix


SEED = 804
Root = tuple[int, int]  # (original vertex, local address)
Cut = tuple[Root, Root]


@dataclass(frozen=True)
class Block:
    nodes: frozenset[int]
    roots: tuple[Root, ...]
    proof: Proof

    def records(self):
        """Give each proof vertex its permanent root name and full leaf path."""
        return {u: (self.roots[i], *path) for u, (i, *path) in self.proof.site.items()}


def components(vertices, pairs):
    """Compute the partition independently and reject loops and cycles."""
    parts = {frozenset([v]) for v in vertices}
    for u, v in pairs:
        x, = (s for s in parts if u in s)
        y, = (s for s in parts if v in s)
        assert x != y
        parts.difference_update((x, y))
        parts.add(x | y)
    return parts


def recognize_valid(g, stats):
    assert validate(g) is None
    ids = {u: i for i, u in enumerate(g.site)}
    result = recognize_mix(g.seq, list(g.site.values()),
                           [(ids[x], ids[y]) for x, y in g.edges])
    assert result.image.join_ok
    stats['validated_graphs'] += 1
    stats['max_pairs'] = max(stats['max_pairs'], len(g.site) // 2)
    return result


class Tree:
    def __init__(self, proofs, cuts):
        self.proofs = tuple(proofs)
        self.cuts = dict(cuts)
        self.vertices = range(len(proofs))
        self.formulas = {(v, i): f for v, g in enumerate(proofs) for i, f in enumerate(g.seq)}
        self.leaves = {((v, i), *path): atom for v, g in enumerate(proofs)
                       for (i, *path), atom in target(g.seq)[0].items()}
        ports = [p for pair in self.cuts.values() for p in pair]
        assert self.proofs and len(set(ports)) == len(ports)
        assert set(ports) <= self.formulas.keys()
        for a, b in self.cuts.values():
            assert dual(self.formulas[a]) == self.formulas[b]
        assert len(components(self.vertices, [(a[0], b[0]) for a, b in self.cuts.values()])) == 1
        self.external = tuple(p for p in self.formulas if p not in ports)

    def initial(self, rng=None):
        def rename(g):
            if rng is None:
                return g
            # Use a fresh name space, including for the two-vertex inputs.
            perm = rng.sample(range(len(g.site)), len(g.site))
            return g.rename({u: ('shuffled', i) for u, i in zip(g.site, perm)})
        return [Block(frozenset([v]), tuple((v, i) for i in range(len(g.seq))), rename(g))
                for v, g in enumerate(self.proofs)]

    def check(self, blocks, pending, stats):
        """Check the full incidence data and sites before the image test."""
        assert pending <= self.cuts.keys()
        gone = self.cuts.keys() - pending
        removed = {p for e in gone for p in self.cuts[e]}
        expected = components(self.vertices, [(self.cuts[e][0][0], self.cuts[e][1][0])
                                              for e in gone])
        assert {b.nodes for b in blocks} == expected
        assert len(blocks) == len(expected) == len(pending) + 1
        owner = {v: b.nodes for b in blocks for v in b.nodes}
        pairs = []
        for e in pending:
            a, b = self.cuts[e]
            pairs.append((owner[a[0]], owner[b[0]]))
            for p in (a, b):
                (part, i), = ((c, i) for c in blocks for i, q in enumerate(c.roots) if q == p)
                assert owner[p[0]] == part.nodes and part.proof.seq[i] == self.formulas[p]
        assert len(components(expected, pairs)) == 1
        seen = []
        for b in blocks:
            assert set(b.roots) == {p for p in self.formulas if p[0] in b.nodes} - removed
            assert len(b.roots) == len(set(b.roots))
            assert b.proof.seq == tuple(self.formulas[p] for p in b.roots)
            labels = target(b.proof.seq)[0]
            for u, record in b.records().items():
                assert self.leaves[record] == labels[b.proof.site[u]]
            seen.extend(b.roots)
        assert sorted(seen) == sorted(self.external + tuple(p for e in pending for p in self.cuts[e]))
        for b in blocks:
            recognize_valid(b.proof, stats)
        stats['states'] += 1

    def step(self, blocks, pending, e, choice, stats):
        assert e in pending
        a, b = self.cuts[e]
        x, = (c for c in blocks if a in c.roots)
        y, = (c for c in blocks if b in c.roots)
        assert x is not y
        i, j = x.roots.index(a), y.roots.index(b)
        roots = x.roots[:i] + x.roots[i+1:] + y.roots[:j] + y.roots[j+1:]
        assert set(roots) == (set(x.roots) | set(y.roots)) - {a, b}
        others = {p for f in pending - {e} for p in self.cuts[f]}
        internal = bool(others.intersection(x.roots)) and bool(others.intersection(y.roots))
        stats['internal'] += int(internal)
        if not isinstance(self.formulas[a], int):
            stats['internal_compound'] += int(internal)
            stats['unhit_compound'] += int(not x.proof.fibre(i) or not y.proof.fibre(j))
        stats['unhit'] += int(not x.proof.fibre(i) or not y.proof.fibre(j))
        stats['both_unhit'] += int(not x.proof.fibre(i) and not y.proof.fibre(j))
        stages = []
        copy, reverse = choice
        z = eliminate(x.proof, i, y.proof, j, copy=copy, reverse=reverse, check=stages.append)
        assert stages.pop() is z
        result = Block(x.nodes | y.nodes, roots, z)
        records = x.records(), y.records()
        old = set(records[0].values()) | set(records[1].values())
        assert all(site in old and site[0] not in (a, b) for site in result.records().values())
        if isinstance(self.formulas[a], int):
            for (side, u, _), site in result.records().items():
                assert site == records[side][u]
        changes = {}
        for p in others.intersection(roots):
            before = x if p in x.roots else y
            n = len(before.proof.fibre(before.roots.index(p)))
            m = len(z.fibre(roots.index(p)))
            changes[p] = (n, m)
            stats['lost_last_hit'] += int(n > 0 and m == 0)
            stats['gained_hits'] += int(m > n)
        new = [c for c in blocks if c is not x and c is not y] + [result]
        self.check(new, pending - {e}, stats)
        for stage in stages:
            recognize_valid(stage, stats)
            stats['intermediate_graphs'] += 1
        stats['steps'] += 1
        return new, changes

    def run(self, order, choices, rng, stats):
        """Compare both runs at every state and over the original boundary."""
        def compare(blocks, shuffled):
            assert len(blocks) == len(shuffled)
            for x, y in zip(blocks, shuffled):
                assert x.nodes == y.nodes and x.roots == y.roots
                assert same_over_target(x.proof, y.proof)
                stats['iso_checks'] += 1

        assert set(order) == self.cuts.keys() and len(order) == len(self.cuts) == len(choices)
        pending = set(order)
        plain, renamed = self.initial(), self.initial(rng)
        self.check(plain, pending, stats)
        self.check(renamed, pending, stats)
        compare(plain, renamed)
        transitions = {}
        for e, opt in zip(order, choices):
            plain, transitions[e] = self.step(plain, pending, e, opt, stats)
            renamed, changes = self.step(renamed, pending, e, opt, stats)
            assert changes == transitions[e]
            pending.remove(e)
            compare(plain, renamed)
        assert not pending
        stats['schedules'] += 1
        # Compare over the fixed original boundary, even for nonplanar orders.
        seq = tuple(self.formulas[p] for p in self.external)

        def externalize(blocks):
            out, = blocks
            final = route(out.proof, seq, [(self.external.index(p),) for p in out.roots])
            fixed = Block(out.nodes, self.external, final)
            assert fixed.records() == out.records()
            return fixed, recognize_valid(final, stats)

        final, info = externalize(plain)
        other, other_info = externalize(renamed)
        compare([final], [other])
        assert info == other_info
        return final.proof, info, transitions


def fixtures():
    p, q, a, b = 1, 2, 3, 4
    case_a, _, _, case_c, *_ = controls()
    x, y, _ = case_a
    yield 'A', Tree([x, y, extra_pair(q, a)],
                    {'e': ((0, 0), (1, 0)), 'f': ((0, 2), (2, 0))})
    x, y, _ = case_c
    yield 'C', Tree([x, y, extra_pair(-q, a)],
                    {'e': ((0, 0), (1, 0)), 'f': ((1, 2), (2, 0))})
    left = paired([p, -p, -p], [(0,), (1,), (0,), (2,)])
    yield 'order', Tree([left, extra_pair(-p, a), extra_pair(-p, b)],
                        {'e': ((0, 0), (1, 0)), 'f': ((1, 1), (2, 0))})
    # The central node uses two distinct positive p roots. Edge 'middle'
    # has other cuts at both ends, and 'blank' joins two unused roots.
    center = paired([p, -p, p, -p, q], [(0,), (1,), (2,), (3,)])
    blank = paired([-q, b, -b], [(1,), (2,)])
    yield 'branch', Tree([center, extra_pair(-p, a), extra_pair(-p, a), blank,
                          extra_pair(-p, b)],
                         {'middle': ((0, 2), (1, 0)), 'leaf': ((0, 0), (2, 0)),
                          'blank': ((0, 4), (3, 0)), 'far': ((1, 1), (4, 0))})
    # A surviving compound root becomes a cut of rank three. Residual leaf
    # paths include repeated occurrences of both polarities of p.
    f = ('&', ('|', ('&', p, p), -q), p)
    yield 'compound', Tree([fan(f), identity(dual(f)), fan(dual(f))],
                           {'e': ((0, 0), (1, 0)), 'f': ((1, 1), (2, 0))})
    # Cut a compound edge with pending cuts at both endpoints. Repeat with
    # both compound ports blank so either side can lose its pending hits.
    g = ('&', p, q)
    yield 'internal', Tree([fan(g), fan(dual(g)), extra_pair(p, a), extra_pair(-q, b)],
                           {'e': ((0, 0), (1, 0)), 'l': ((0, 1), (2, 0)), 'r': ((1, 2), (3, 0))})
    yield 'empty', Tree([empty(g), empty(dual(g)), extra_pair(-a, b), extra_pair(a, b)],
                        {'e': ((0, 0), (1, 0)), 'l': ((0, 1), (2, 0)), 'r': ((1, 2), (3, 0))})


def prufer(n, code):
    """Decode each labelled tree exactly once."""
    if n == 1:
        return
    degree = Counter(code)
    free = set(range(n))
    for v in code:
        leaf = min(w for w in free if degree[w] == 0)
        yield leaf, v
        free.remove(leaf)
        degree[v] -= 1
    yield tuple(sorted(free))


def labelled_trees(rng):
    """All shapes and labellings up to four vertices, one decoration each."""
    for n in range(1, 5):
        for code in product(range(n), repeat=max(n - 2, 0)):
            # An unrelated pair at every vertex keeps unhit-only nodes valid.
            seq = [[3, -3] for _ in range(n)]
            sites = [[(0,), (1,)] for _ in range(n)]

            def port(v, lit):
                i = len(seq[v])
                seq[v].append(lit)
                if rng.randrange(4):  # a hit and its own axiom partner
                    seq[v].append(-lit)
                    sites[v].extend([(i,), (i+1,)])
                return v, i

            cuts = {}
            for e, (u, v) in enumerate(prufer(n, code)):
                atom = rng.choice((1, -1, 2, -2))
                cuts[e] = port(u, atom), port(v, -atom)
            yield 'labelled', Tree([paired(s, f) for s, f in zip(seq, sites)], cuts)


def suite():
    if not __debug__:
        raise RuntimeError('Run without -O so the regression checks are enabled')
    rng = random.Random(SEED)
    stats = Counter()
    outputs = {'ef': {}, 'fe': {}}
    attached = {}
    for name, tree in [*fixtures(), *labelled_trees(random.Random(SEED))]:
        stats['trees'] += 1
        for order in permutations(tree.cuts):
            stats['orders'] += 1
            options = [list(product((0, 1), (0,) if isinstance(
                tree.formulas[tree.cuts[e][0]], int) else (0, 1))) for e in order]
            for choices in product(*options):
                g, info, transitions = tree.run(order, choices, rng, stats)
                if name in ('A', 'C'):
                    attached.setdefault((name, ''.join(order)), set()).add(info.vertices)
                    if order[0] == 'e':
                        assert transitions['e'][tree.cuts['f'][0]] == (1, 0 if name == 'A' else 2)
                    if name == 'A':
                        assert hits(g) == (1, 1, 0, 0, 0)
                        assert info.vertices == 2 and not info.image.covers
                    else:
                        k = 1 + choices[1][0] if order[0] == 'e' else 2
                        assert hits(g) == (2, 1, 1, 2, 2, k, k)
                        assert (info.vertices, info.joins, info.lkstar_mixes) == (8+2*k, 1, 2+k)
                if name == 'order':
                    key = len(g.fibre(2)), len(g.fibre(5))
                    i, j = key
                    assert not g.edges and hits(g) == (1, 1, i, i, 2, j, j)
                    assert info.vertices == 4 + 2*(i+j)
                    prev = outputs[''.join(order)].setdefault(key, g)
                    assert same_over_target(g, prev)
    assert set(outputs['ef']) == {(1, 1), (1, 2), (2, 1), (2, 2)}
    assert set(outputs['fe']) == {(1, 1), (2, 2)}
    for i, x in outputs['ef'].items():
        for j, y in outputs['fe'].items():
            assert same_over_target(x, y) == (i == j)
    assert all(stats[k] > 0 for k in ('internal', 'unhit', 'both_unhit',
                                       'internal_compound', 'unhit_compound',
                                       'gained_hits', 'lost_last_hit'))
    print('Attached vertex counts:', {k: sorted(v) for k, v in attached.items()})
    print('Order example (pair counts -> vertices):',
          {k: {c: len(g.site) for c, g in v.items()} for k, v in outputs.items()})
    return stats


if __name__ == '__main__':
    print('Seed', SEED, dict(suite()), 'mismatches 0')

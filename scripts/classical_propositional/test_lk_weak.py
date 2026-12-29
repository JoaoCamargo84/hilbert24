"""Tests for the G5 model (scripts/classical_propositional/lk_weak.py); see docs/classical/propositional/experiments.md. Run from the project root:

    python -m unittest scripts.classical_propositional.test_lk_weak          default run (a few minutes)
    python scripts/classical_propositional/test_lk_weak.py --long            large runs (or set LKWEAK_LONG=1)

Every test uses a fixed seed. A failure means a claim of G5_PROOF.md, G5_LOCAL.md,
G5_FULL.md or G5_OBSTRUCTION.md is contradicted by the model (or the model is wrong):
report the counterexample, do not weaken the test."""

import os
import random
import sys
import unittest
from collections import Counter

if __name__ == '__main__' and '--long' in sys.argv:
    sys.argv.remove('--long')
    os.environ['LKWEAK_LONG'] = '1'
if __name__ == '__main__':
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from scripts.classical_propositional import lk_weak as lw  # noqa: E402

LONG = os.environ.get('LKWEAK_LONG') == '1'
RESULTS = {}


def size(default, long):
    return long if LONG else default


def report(key, value):
    RESULTS[key] = value


def rand_ordinary(rng, fresh, *, any_c, compound, lo=2, hi=8):
    return lw.rand_proof(rng, rng.randint(lo, hi), fresh, any_c=any_c, compound=compound)


def with_disjunction_contraction(rng, d, fresh):
    """Add a contraction on a disjunction: Mix with an η-expanded copy, then contract."""
    c = lw.conclusion(d)
    disj = [o for o in sorted(c, key=repr) if c[o][0] == 'or']
    if not disj:
        o = rng.choice(sorted(c, key=repr))
        x = fresh()
        d = ('or1', x, lw.lit('e'), o, d)
        disj = [x]
        c = lw.conclusion(d)
    o = rng.choice(disj)
    copy = lw.eta(c[o], fresh(), fresh())
    other = next(x for x, F in lw.conclusion(copy).items() if F == c[o])
    return ('C', fresh(), o, other, ('mix', d, copy))


def walk(rng, d, steps, moves, fresh, any_c=True):
    for _ in range(steps):
        cands = [d2 for _, d2 in lw.neighbours(d, moves, fresh, any_c=any_c, grow=True)
                 if lw.well_formed(d2, any_c)]
        if not cands:
            break
        d = rng.choice(cands)
    return d


class T1TheoremA(unittest.TestCase):
    """G5_PROOF.md Theorem A and G5_FULL.md Theorem A_F: Hub_S(Ilax π) ≅ pad_Γ(I?(ε_S π))."""

    def run_case(self, any_c, compound, seed, trials):
        rng, fresh = random.Random(seed), lw.Fresh()
        forced = 0
        for t in range(trials):
            d = rand_ordinary(rng, fresh, any_c=any_c, compound=compound)
            conc = lw.conclusion(d)
            S = frozenset(x for x in conc if rng.random() < 0.3) if t % 2 else frozenset()
            forced += bool(S)
            e = lw.eps(d, S)
            if e is not None:
                self.assertTrue(lw.iso(lw.hub(e), lw.lax(e)), f'ε_S(π) has garbage: {d}, {S}')
            self.assertTrue(lw.iso(lw.hub(lw.marks(d, S)), lw.pad_core(conc, e)),
                            f'Theorem A fails: {d}, S={S}')
        return forced

    def test_lkstarw(self):
        n = size(300, 2000)
        f = self.run_case(False, False, 1, n)
        report('T1 LK*W', (n, f))

    def test_full_calculus(self):
        n = size(300, 2000)
        f = self.run_case(True, True, 2, n)
        report('T1 LK*W^DE', (n, f))


class L1Soundness(unittest.TestCase):
    """G5_LOCAL.md Proposition S and G5_FULL.md Proposition S_F: CP‡(l) ≅ CP‡(r) in random
    contexts with marks; the coarse excision (negative control) must fail somewhere."""

    MOVES = ('O1', 'O2', 'O3', 'O4', 'O5', 'M1', 'M2', 'M3', 'M4', 'M5', 'E',
             'Dvv', 'D0v', 'D01', 'D00')

    def test_moves_sound_in_context(self):
        rng, fresh = random.Random(3), lw.Fresh()
        n = size(60, 400)
        table = {}
        for name in self.MOVES:
            ok = 0
            for _ in range(n):
                inst = lw.instance(name, rng, fresh)
                if inst is None:
                    continue
                l, r = inst
                self.assertEqual(lw.conclusion(l), lw.conclusion(r), name)
                l2, r2 = lw.same_context(rng, l, r, rng.randint(0, 5), fresh)
                self.assertTrue(lw.cp_iso(l2, r2), f'{name} unsound: {l2} / {r2}')
                ok += 1
            self.assertGreater(ok, 0, name)
            table[name] = ok
        report('L1', table)

    def test_coarse_excision_control_fails(self):
        rng, fresh = random.Random(4), lw.Fresh()
        n = size(100, 400)
        differ = sum(not lw.cp_iso(*lw.instance('BAD', rng, fresh)) for _ in range(n))
        self.assertGreater(differ, 0)
        report('L1 control', (n, differ))


class F1DE(unittest.TestCase):
    """G5_FULL.md Proposition S_F: D (four shapes) and E leave Ilax unchanged."""

    def test_d_and_e_keep_ilax(self):
        rng, fresh = random.Random(5), lw.Fresh()
        n = size(60, 300)
        table = Counter()
        for name in ('Dvv', 'D0v', 'D01', 'D00', 'E'):
            for _ in range(n):
                inst = lw.instance(name, rng, fresh)
                if inst is None:
                    continue
                l, r = inst
                self.assertTrue(lw.iso(lw.lax(l), lw.lax(r)), f'{name} changes Ilax: {l}')
                table[name] += 1
        report('F1', dict(table))


class L2LemmaR(unittest.TestCase):
    """G5_LOCAL.md Lemma R / Theorem L: the strategy on †_S π ends in W_{Γ⁻_S}(ε_S π),
    all its dead/alive claims hold, and it uses only O1–O4 and M1–M5."""

    def test_strategy_reaches_gc(self):
        rng, fresh = random.Random(6), lw.Fresh()
        n = size(400, 2000)
        used = Counter()
        for t in range(n):
            d = rand_ordinary(rng, fresh, any_c=bool(t % 3 == 0), compound=bool(t % 3 == 0))
            conc = lw.conclusion(d)
            S = frozenset(x for x in conc if rng.random() < 0.25) if t % 2 else frozenset()
            log = Counter()
            ws, core = lw.lemma_r(d, S, log)
            e = lw.eps(d, S)
            if e is None:
                self.assertEqual(core, ('star',))
                self.assertEqual(ws, conc)
            else:
                self.assertEqual(core, e)
                self.assertEqual(ws, lw.dead(d, S))
            self.assertTrue(set(log) <= set(lw.THEOREM_L), log)
            used.update(log)
        report('L2', (n, dict(used)))

    def test_strategy_without_m3(self):
        """G5_LOCAL.md §6, Remark on M3: the variant R′ reaches gc without M3; marks left
        on dead weakenings lie in S, and none remain when S = ∅."""
        rng, fresh = random.Random(12), lw.Fresh()
        n = size(400, 3000)
        used = Counter()
        for t in range(n):
            d = rand_ordinary(rng, fresh, any_c=bool(t % 3 == 0), compound=bool(t % 3 == 0))
            conc = lw.conclusion(d)
            S = frozenset(x for x in conc if rng.random() < 0.3) if t % 2 else frozenset()
            log = Counter()
            ws, T, core = lw.lemma_r_no_m3(d, S, log)
            e = lw.eps(d, S)
            if e is None:
                self.assertEqual((core, ws), (('star',), conc))
            else:
                self.assertEqual(core, e)
                self.assertEqual(ws, lw.dead(d, S))
            self.assertTrue(T <= S and T <= set(ws))
            if not S:
                self.assertEqual(T, set())
            self.assertNotIn('M3', log)
            used.update(log)
        report('L2 without M3', (n, dict(used)))

    def test_explicit_search_reaches_gc(self):
        """Theorem L by explicit move applications on small derivations."""
        found = {}
        for name, (d, _) in lw.ABLATION_SAMPLES.items():
            ok, states, _ = lw.search(d, lw.gc(d), set(lw.THEOREM_L), lw.nodes(d) + 4,
                                      size(60000, 200000))
            self.assertTrue(ok, f'gc not reached for {name}')
            found[name] = states
        report('L2 search', found)


class F2Normalisation(unittest.TestCase):
    """G5_FULL.md Lemma Nm: normalisation keeps Ilax and removes contractions on
    disjunctions and compound axioms."""

    def test_normalisation(self):
        rng, fresh = random.Random(7), lw.Fresh()
        n = size(150, 800)
        log_total = Counter()
        for _ in range(n):
            d = rand_ordinary(rng, fresh, any_c=True, compound=True)
            for _ in range(rng.randint(1, 2)):
                d = with_disjunction_contraction(rng, d, fresh)
            out, log = lw.normalise(d)
            self.assertEqual(lw.conclusion(out), lw.conclusion(d))
            self.assertTrue(lw.iso(lw.lax(out), lw.lax(d)), f'Ilax changed: {d}')
            lw.conclusion(out, any_c=False)  # no contraction on a disjunction left
            self.assertFalse(any(x[0] == 'ax' and x[3][0] != 'lit' for _, x in lw.positions(out)))
            log_total.update(log)
        self.assertGreater(log_total['D'], 0)
        self.assertGreater(log_total['E'], 0)
        report('F2', (n, dict(log_total)))


class T2Canonicity(unittest.TestCase):
    """G5_PROOF.md Theorem B and G5_FULL.md Theorem B_F (corrected): CP(π) ≅ CP(π′) iff the
    LK* cores of gc after normalisation are related by the 24 families (lkstar's G4 search)."""

    def test_positive_pairs(self):
        rng, fresh = random.Random(8), lw.Fresh()
        n = size(25, 150)
        moves = {'O1', 'O2', 'O3', 'O4', 'O5'}
        checked = skipped = 0
        while checked < n:
            d = rand_ordinary(rng, fresh, any_c=True, compound=True, lo=2, hi=5)
            if rng.random() < 0.5:
                d = with_disjunction_contraction(rng, d, fresh)
            d2 = walk(rng, d, rng.randint(1, 4), moves, fresh)
            if not lw.core_small(lw.core_of(d)):
                # lkstar's exhaustive search would be too slow: check only CP isomorphism
                self.assertTrue(lw.cp_iso(d, d2))
                skipped += 1
                continue
            self.assertTrue(lw.cp_iso(d, d2))
            self.assertTrue(lw.g4_related(lw.core_of(d), lw.core_of(d2)), f'{d} / {d2}')
            checked += 1
        report('T2 positive', (checked, skipped))

    def test_pairs_from_g4_classes(self):
        """All derivations of small sequents (from lkstar), each wrapped in the same garbage
        context and shuffled by sound moves; compare CP iso with G4 relatedness."""
        from scripts.classical_propositional import lkstar as lk
        rng, fresh = random.Random(9), lw.Fresh()
        # The first two sequents have a single CP / G4 class (they were the original choice,
        # which exercised only the "isomorphic" side); the others have several classes.
        cases = [((('&', 1, 2), -1, -2, 3, -3), 0), ((('|', 1, 2), -1, -2), 1),
                 ((1, -1), 2), ((('&', 1, -1), ('|', -1, 1)), 1),
                 ((('|', 1, 2), -1, -2), 2), ((('&', 1, 2), -1, -2, 3, -3), 1)]
        if LONG:
            cases.append((lk.REMARK4, 2))
        garbage = ('and', 'gx', 'ga', ('W', 'ga', lw.lit('g'), ('ax', 'gp', 'gq', lw.lit('h'))),
                   'gb', ('ax', 'gb', 'gr', lw.lit('k')))
        agree = Counter()
        for seq, bound in cases:
            ps = lk.proofs(seq, bound)
            ds = [lw.from_lkstar(seq, p) for p in ps]
            wrapped = []
            for d in ds:
                w = ('mix', d, garbage) if rng.random() < 0.5 else ('mix', garbage, d)
                wrapped.append(walk(rng, w, rng.randint(0, 3), {'O1', 'O2', 'O3', 'O4'}, fresh))
            cores = [lw.core_of(w) for w in wrapped]
            pairs = [(i, j) for i in range(len(ds)) for j in range(i + 1, len(ds))]
            rng.shuffle(pairs)
            for i, j in pairs[:size(200, 2000)]:
                a = lw.cp_iso(wrapped[i], wrapped[j])
                b = lw.g4_related(cores[i], cores[j])
                self.assertEqual(a, b, f'Theorem B disagreement on {seq}: {ps[i]} / {ps[j]}')
                agree['iso' if a else 'not iso'] += 1
        self.assertGreater(agree['iso'], 0)
        self.assertGreater(agree['not iso'], 0)
        report('T2 classes', dict(agree))


class L4Ablation(unittest.TestCase):
    """Bounded ablation of the moves of Theorem L (G5_LOCAL.md §8, open point 1)."""

    def test_ablation(self):
        cap, limit = (4, 30000) if not LONG else (5, 200000)
        result = lw.ablation(cap_extra=cap, limit=limit)
        for name, row in result.items():
            self.assertTrue(row['full'][0], f'full move set does not reach gc on {name}')
        needed = {x: sorted(n for n, row in result.items() if row[x][0] == 'not reached')
                  for x in lw.THEOREM_L}
        # observed with the default bounds (docs/classical/propositional/experiments.md): every move except M3 is needed on
        # some sample; M3 is never needed on these samples
        for x in lw.THEOREM_L:
            if x == 'M3':
                self.assertEqual(needed[x], [], x)
            else:
                self.assertTrue(needed[x] or any(r[x][0] == 'limit' for r in result.values()), x)
        witnesses, stats = lw.smallest_witnesses(size(3, 4))
        smallest = {x: (w[0], w[1]) if w else None for x, w in witnesses.items()}
        self.assertEqual({x for x, w in smallest.items() if w and w[0] == 3}, {'O1', 'O2', 'O3'})
        if LONG:
            self.assertEqual({x for x, w in smallest.items() if w and w[0] == 4},
                             {'O4', 'M1', 'M4', 'M5'})
        self.assertIsNone(smallest['M3'])
        self.assertIsNone(smallest['M2'])  # M2's smallest witness is the 5-node sample
        self.assertEqual(result['dead disjunction']['M2'][0], 'not reached')
        report('L4 smallest', {'enumerated up to': size(3, 4), 'stats': dict(stats),
                               'witness': {x: (w[0], repr(w[1])) if w else None
                                           for x, w in smallest.items()}})
        l, r = lw.schematic_m3()
        found, states, exhausted = lw.search(l, r, set(lw.THEOREM_L) - {'M3'},
                                             lw.nodes(l) + cap, limit)
        report('L4', {'cap_extra': cap, 'limit': limit, 'needed on': needed,
                      'M3 schematic': ('derivable' if found else
                                       'not derivable within bounds' if exhausted else 'limit',
                                       states),
                      'rows': {n: {x: v[0] for x, v in row.items() if x != 'full'}
                               for n, row in result.items()}})


class NObstruction(unittest.TestCase):
    """G5_LOCAL.md Theorem N and G5_OBSTRUCTION.md Theorem N_DE (bounded regression)."""

    def test_psi_invariant(self):
        n, k = 8, 5
        p = lw.pi_n(n)
        self.assertEqual(lw.psi(p, k, n), n - k + 1)
        self.assertEqual(lw.psi(lw.gc(p), k, n), 0)
        self.assertEqual(len(lw.hub(p)[1]), 2)  # only the d-couple survives
        rng, fresh = random.Random(10), lw.Fresh()
        moves = {'O1', 'O2', 'O3', 'O4', 'O5'}
        for _ in range(size(6, 30)):
            d = p
            for _ in range(size(8, 30)):
                cands = [d2 for _, d2 in lw.neighbours(d, moves, fresh, any_c=False)
                         if lw.well_formed(d2, any_c=False) and lw.nodes(d2) <= lw.nodes(p) + 6]
                d = rng.choice(cands)
                self.assertTrue(lw.cp_iso(d, p))
                self.assertGreaterEqual(lw.psi(d, k, n), 4)

    def test_clique_invariant_and_local_replacements(self):
        self.assertTrue(lw.clq(lw.pi_y(2, 2), 2))
        self.assertFalse(lw.clq(lw.gc(lw.pi_y(2, 2)), 2))
        tried, sound, cex = lw.local_replacements(lw.pi_y(2, 2), 2, lambda d: lw.clq(d, 2))
        self.assertIsNone(cex, cex)
        rows = {'s=2 pi^Y': (tried, sound)}
        # further derivations of the same sequent, reached by random sound moves
        rng, fresh = random.Random(11), lw.Fresh()
        start = lw.pi_y(2, 2)
        extra = Counter()
        for _ in range(size(5, 25)):
            d = walk(rng, start, rng.randint(2, 6), {'O1', 'O2', 'O3', 'O4', 'O5'}, fresh)
            if lw.nodes(d) > 16 or not lw.clq(d, 2):
                continue
            t2, s2, c2 = lw.local_replacements(d, 2, lambda x: lw.clq(x, 2))
            self.assertIsNone(c2, c2)
            extra['derivations'] += 1
            extra['tried'] += t2
            extra['cp-preserving'] += s2
        rows['s=2 walked'] = dict(extra)
        # control: without the tower a size-3 replacement garbage-collects Y
        tried_c, sound_c, cex_c = lw.local_replacements(lw.pi_y(2, 0), 3, lambda d: lw.clq(d, 2))
        self.assertIsNotNone(cex_c)
        rows['control s=3 no tower'] = (tried_c, sound_c)
        if LONG:
            tried3, sound3, cex3 = lw.local_replacements(lw.pi_y(3, 3), 3, lambda d: lw.clq(d, 3))
            self.assertIsNone(cex3, cex3)
            rows['s=3 pi^Y'] = (tried3, sound3)
        report('N', rows)

    def test_raw_substitution_is_not_readdressing(self):
        """docs/classical/propositional/proofs/G5_OBSTRUCTION.md §11: substituting stored addresses inside a hole breaks Lemma N2.

        Readdressing in G5_LOCAL.md §5.1 is transport along the hole's root addresses, which
        the model's `rename` implements. A raw transposition of two leaf addresses changes
        which occurrence each rule consumes. It preserves CP here but destroys Clq.
        """
        rows = {}
        for m in (2, 3, 4):
            sigma, sigma2, h, h2 = lw.raw_transposition_pair(m, m)
            for d in (sigma, sigma2):
                self.assertTrue(lw.well_formed(d, any_c=False))
            self.assertEqual(lw.conclusion(sigma), lw.conclusion(lw.pi_y(m, m)))
            self.assertEqual(lw.conclusion(sigma2), lw.conclusion(sigma))
            self.assertEqual(lw.conclusion(h2), lw.conclusion(h))
            self.assertTrue(lw.cp_iso(sigma, sigma2))
            self.assertTrue(lw.clq(sigma, m))
            self.assertFalse(lw.clq(sigma2, m))
            # h′ is not a transport of h: the full drawings differ
            self.assertFalse(lw.iso(lw.lax(h), lw.lax(h2)))
            # the transport of the same transposition keeps the clique
            moved = lw.rename(sigma, {'i': 'j', 'j': 'i'})
            self.assertTrue(lw.well_formed(moved, any_c=False))
            self.assertTrue(lw.cp_iso(sigma, moved))
            self.assertTrue(lw.clq(moved, m))
            rows[f'm=t={m}'] = {'nodes': lw.nodes(sigma),
                                'edges': (len(lw.ilax(sigma)[2]), len(lw.ilax(sigma2)[2]))}
        report('N raw substitution', rows)


def print_results():
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    if RESULTS:
        print('\nRESULTS')
        for key in sorted(RESULTS):
            print(f'  {key}: {RESULTS[key]}')


if __name__ == '__main__':
    try:
        unittest.main(exit=False, verbosity=2)
    finally:
        print_results()

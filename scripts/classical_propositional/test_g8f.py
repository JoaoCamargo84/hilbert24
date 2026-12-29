"""Regression tests for G8f. The full samples run in check_g8f."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
import unittest

if __package__:
    from . import check_g8f as c, stepwise_cut as syn, stepwise_play as play
else:
    import check_g8f as c
    import stepwise_cut as syn
    import stepwise_play as play

EXAMPLES = {name: rest for name, *rest in c.examples()}


def weak(seq):
    """A code for the sequence followed by 9 and its dual."""
    return syn.pad(tuple(seq), ('ax', 9))


class StepwiseTests(unittest.TestCase):
    def test_list_rules(self):
        tail = 9, -9
        for a, b, d in product(range(3), repeat=3):
            l, m, k = tuple(range(1, 1+a)), tuple(range(3, 3+b)), tuple(range(5, 5+d))
            for p, want in [
                    (syn.roll(a, b, weak(l+m)), m+l+tail),
                    (syn.gather(d, weak(k+k)), k+tail),
                    (syn.collect(a, d, weak(l+k+k)), l+k+tail),
                    (syn.combine(a, b, d, weak(l+k+m+k)), l+m+k+tail)]:
                self.assertEqual(syn.judge(p), want)
            # These two act on the whole conclusion.
            p = syn.fill(a+2, k, syn.roll(2, a, ('ex', tuple(range(a, a+2))+tuple(range(a)),
                                                  weak(l))))
            self.assertEqual(syn.judge(p), l+tail+k)
            t = l+k+m+k+k
            p = syn.triple(a, b, d, syn.roll(2, 0, ('ex', tuple(range(len(t))), weak(t))))
            self.assertEqual(syn.judge(p)[:a+b], l+m)

    def test_a_code_prints_its_row(self):
        for name, (x, i, y, j, *_) in EXAMPLES.items():
            for g, k in ((x, i), (y, j)):
                l, _ = c.slots(g, k)
                for p in (play.code(l), play.code(l, play.random.Random(3))):
                    self.assertEqual(syn.judge(p), c.syn.ctx(l), name)
                    self.assertIsNotNone(syn.names(syn.value(p), l), name)

    def test_named_traces(self):
        checks = c.Checks()
        c.named(checks)
        rows = [line.split() for line in checks.lines]
        self.assertEqual(len(rows), 2*len(EXAMPLES))
        # The visible names, the cuts and the result do not depend on the
        # side that leads.
        for a, b in zip(rows[::2], rows[1::2]):
            self.assertEqual(a[1], b[1])
            self.assertEqual(a[6:], b[6:])
        self.assertEqual({r[1]: int(r[8]) for r in rows},
                         {'left': 3, 'right': 3, 'empty-left': 1, 'empty-right': 1,
                          'empty-both': 1, 'blank': 1, 'copies': 166, 'damage': 34, 'first': 27,
                          'second': 27, 'C': 83, 'fading': 48})

    def test_corruptions(self):
        checks = c.Checks()
        c.corruptions(checks)
        rejected = {k[1] for k in checks.stats if k[0] == 'rejected'}
        self.assertEqual(rejected, {'ticket', 'copy name', 'returned socket', 'cut address',
                                    'literal copy', 'edge address'})
        c.discrimination(checks)
        self.assertEqual(checks.stats['related'], 39)

    def test_limits(self):
        checks = c.Checks()
        c.limits(checks)
        self.assertIn('12 vertices', checks.lines[0])

    def test_complete_exploration(self):
        checks = c.Checks()
        c.exploration(checks, 'left')
        line, = checks.lines
        self.assertIn('pairs 58 moves 141 finished 2 unexamined 0', line)
        self.assertTrue(line.endswith('0 beyond the second'))

    def test_exchanges_never_end(self):
        """Related pairs, live marks and no progress."""
        x = c.paired([c.F, 3, 4, -1, -2], [(0, 0), (3,), (0, 1), (4,)], [(0, 2)])
        player = play.begin(c.Checks(), x, 0, c.fan(c.dual(c.F)), 0)
        play.expand(player, (), 'left')
        path = ()
        for _ in range(40):
            order = 0, 2, 1, 3, 4
            play.single(player, path, (order, None, None))
            path += (0,)
            self.assertTrue(syn.lively(player.a) and syn.vital(player.c))
        self.assertEqual(player.syntax.count(('cross', 'ex', True)), 40)
        self.assertEqual(len(player.owned), 1)

    def test_orders(self):
        checks = c.Checks()
        c.forests(checks, 'order')
        self.assertIn('lost [(1, 2), (2, 1)]', checks.lines[-1])
        tree = dict(c.trees())['order']
        stage = play.Stage(tree, ('f', 'e'), checks, c.Block)
        with self.assertRaises(AssertionError):
            stage.open('e')

    def test_text(self):
        for name, by in product(('left', 'fading', 'ten'), ('syntax', 'graph')):
            checks = c.Checks(viewer=c.Printer())
            out = StringIO()
            with redirect_stdout(out):
                if name == 'ten':
                    c.ten(checks, by)
                else:
                    x, i, y, j, copy, rev, context = EXAMPLES[name]
                    c.phase(checks, name, x, i, y, j, copy, rev, by, context=context)
            text = out.getvalue()
            steps = text.count('\n[')+text.startswith('[')
            for key in ('  term ', '  match '):
                self.assertGreaterEqual(text.count(key), steps)
            self.assertIn('owned by frame', text)
            self.assertIn('pending' if name != 'fading' else 'links', text)
            self.assertEqual(text.count('== checkpoint'), 3 if name == 'ten' else 0)


if __name__ == '__main__':
    unittest.main()

"""Regression tests for G11. The full searches run in check_g11."""
import unittest

if __package__:
    from . import check_g11 as c
else:
    import check_g11 as c


class SchemeTests(unittest.TestCase):
    def test_families(self):
        self.assertEqual([len(c.MIXLESS), len(c.TOPS), len(c.RAW), len(c.UNITS)], [43, 47, 10, 12])
        self.assertEqual(len(c.NEEDED), 17)
        self.assertLessEqual(c.NEEDED, set(c.MIXLESS))

    def test_instances_are_sound(self):
        for schemes, raw, units in c.FAMILIES.values():
            for name, scheme in schemes.items():
                p, q = c.instance(scheme, (True, raw, units, False))
                self.assertTrue(c.sound(p, q), name)

    def test_unsound_change_is_rejected(self):
        # A mark on a live conjunct changes the drawing.
        p = c.w.lit('p')
        a, b = ('ax', 'x0', 'y', p), ('ax', 'x1', 'z', p)
        good = 'and', 'x', 'x0', a, 'x1', b
        self.assertFalse(c.sound(good, ('and', 'x', 'x0', a, 'x1', ('mark', 'x1', b))))

    def test_ghosts_are_not_contracted(self):
        d = c.named(('mix', c.one('x'), c.one('y')))
        self.assertFalse(c.legal(('C', 'g', ('ghost', 0), ('ghost', 1), d), True, True))
        self.assertTrue(c.legal(('C', 'z', 'x', 'y', d), True, False))
        self.assertFalse(c.legal(('C', 'z', 'x', 'y', d), False, False))

    def test_short_path(self):
        (key, _), = c.scheme_case('mixless', 'm1R', True).items()
        self.assertEqual(key[3:], ('path', '3 steps'))


    def test_easy_instance_of_a_needed_scheme(self):
        # In the smallest instance of `wun_ctr` one copy is weakened, and rotations get round the
        # scheme. In the pair of `wun_ctr_needed` both copies are used.
        (key, _), = c.scheme_case('mixless', 'wun_ctr', True).items()
        self.assertEqual(key[3], 'path')
        for name in ('wun_ctr', 'm2un_ctr', 'm2side_or2', 'm2side_ctr', 'delt true', 'delf true'):
            p, q = map(c.named, c.separated(name))
            self.assertTrue(c.sound(p, q), name)
            self.assertEqual(c.mixes(p)+c.mixes(q), 0)


class TruthTests(unittest.TestCase):
    def test_waypoints(self):
        for n in (1, 2, 5):
            points = c.truth_path(n)
            self.assertEqual((c.truths(points[0]), c.truths(points[-1])), (n+2, 1))
            self.assertTrue(all(c.sound(p, q) for p, q in zip(points, points[1:])))
            self.assertFalse(any(map(c.mixes, points)))


if __name__ == '__main__':
    unittest.main()

"""Three two-cut paths for G8c. The two remaining port positions are supplied by hand."""
from itertools import product

if __package__:
    from .check_g8a import paired, recognize
    from .check_g8b import controls, same_over_target
    from .compound_cut import eliminate
else:
    from check_g8a import paired, recognize
    from check_g8b import controls, same_over_target
    from compound_cut import eliminate


def check(g):
    # recognize first runs the independent Annals validator from check_g8a.
    result = recognize(g)
    assert result.image.join_ok
    return result


def hits(g):
    return tuple(len(g.fibre(i)) for i in range(len(g.seq)))


def extra_pair(x, y):
    """Two independent axioms on distinct atoms."""
    return paired([x, -x, y, -y], [(0,), (1,), (2,), (3,)])


def attached_ports():
    """Extend G8b examples A and C at a residual q occurrence."""
    p, q, a = 1, 2, 3
    case_a, _, _, case_c, *_ = controls()
    for case, attached, index, expected in [
        (case_a, extra_pair(q, a), 1, (-p, -q, p)),
        (case_c, extra_pair(-q, a), 4, (('&', -p, -p), -q, -q, p, q)),
    ]:
        x, y, reference = case
        for g in (x, y, attached):
            check(g)
        assert len((x if index == 1 else y).fibre(2)) == 1
        for copy, reverse in product((0, 1), repeat=2):
            z = eliminate(x, 0, y, 0, copy=copy, reverse=reverse, check=check)
            assert z.seq == expected and check(z) == reference
            assert len(z.fibre(index)) == (0 if index == 1 else 2)
            for second in (0, 1):
                w = eliminate(z, index, attached, 0, copy=second, check=check)
                r = check(w)
                if index == 1:
                    assert w.seq == (-p, p, -q, a, -a)
                    assert hits(w) == (1, 1, 0, 0, 0)
                    assert r.vertices == 2 and not r.image.covers
                else:
                    assert w.seq == (('&', -p, -p), -q, -q, p, q, a, -a)
                    assert hits(w) == (2, 1, 1, 2, 2, 1 + second, 1 + second)
                    assert (r.vertices, r.joins, r.lkstar_mixes) == (10 + 2*second, 1, 3 + second)


def cut_orders():
    """Compare both orders and every atomic orientation over one fixed boundary."""
    p, a, b = 1, 2, 3
    left = paired([p, -p, -p], [(0,), (1,), (0,), (2,)])
    middle = extra_pair(-p, a)
    right = extra_pair(-p, b)
    for g in (left, middle, right):
        check(g)
    outputs = {'ef': {}, 'fe': {}}
    for e, f in product((0, 1), repeat=2):
        lm = eliminate(left, 0, middle, 0, copy=e, check=check)
        mr = eliminate(middle, 1, right, 0, copy=f, check=check)
        assert lm.seq == (-p, -p, p, a, -a) and len(lm.fibre(2)) == 2
        assert mr.seq == (-p, a, -a, p, b, -b) and len(mr.fibre(0)) == 1
        for order, g in [
            ('ef', eliminate(lm, 2, right, 0, copy=f, check=check)),
            ('fe', eliminate(left, 0, mr, 0, copy=e, check=check)),
        ]:
            r = check(g)
            assert g.seq == (-p, -p, a, -a, p, b, -b)
            i, j = len(g.fibre(2)), len(g.fibre(5))
            assert hits(g) == (1, 1, i, i, 2, j, j)
            assert r.vertices == 4 + 2*(i + j) and not g.edges
            previous = outputs[order].setdefault((i, j), g)
            assert same_over_target(previous, g)
    assert set(outputs['ef']) == {(1, 1), (1, 2), (2, 1), (2, 2)}
    assert set(outputs['fe']) == {(1, 1), (2, 2)}
    for key, g in outputs['ef'].items():
        assert any(same_over_target(g, h) for h in outputs['fe'].values()) == (key[0] == key[1])
    return {order: sorted({len(g.site) for g in graphs.values()})
            for order, graphs in outputs.items()}


if __name__ == '__main__':
    attached_ports()
    print('G8b A and C with an attached cut: 16 runs passed')
    print('Final vertex counts by cut order (8 runs):', cut_orders())

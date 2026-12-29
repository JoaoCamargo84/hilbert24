"""Three compound-cut examples with specified tensor premises.

These are regression fixtures for G8b. The decompositions are supplied
by hand. There is no general procedure for extracting them in this file.
"""

if __package__:
    from .atomic_cut import cut
    from .check_g8a import paired, recognize
else:
    from atomic_cut import cut
    from check_g8a import paired, recognize


def principal(left, right, opened, slots):
    """Use G8a twice on A,G / B,H / dual A,dual B,D, using the given slots."""
    for proof in (left, right, opened):
        assert recognize(proof).image.join_ok
    mid = cut(left, 0, opened, 0, copy=1)
    assert recognize(mid).image.join_ok
    g = len(left.seq) - 1
    raw = cut(mid, g, right, 0, copy=0)
    assert recognize(raw).image.join_ok

    # G8a concatenated G,D,H. Give each of those roots its original slot.
    assert sorted(slots) == list(range(len(raw.seq)))
    order = sorted(range(len(slots)), key=slots.__getitem__)
    return raw._replace(
        seq=tuple(raw.seq[i] for i in order),
        site={v: (slots[z], *path) for v, (z, *path) in raw.site.items()},
    )


def lost_coverage():
    p, q = 1, 2
    x = paired([('&', p, q), -p, -q], [(0, 0), (1,), (0, 1), (2,)], [(0, 2)])
    y = paired([('|', -p, -q), p], [(0, 0), (1,)])
    assert all(recognize(t).lkstar_mixfree for t in (x, y))
    z = principal(paired([p, -p], [(0,), (1,)]),
                  paired([q, -q], [(0,), (1,)]),
                  paired([-p, -q, p], [(0,), (2,)]), (0, 2, 1))
    r = recognize(z)
    assert z.seq == (-p, -q, p) and not z.fibre(1)
    assert r.image.join_ok and not r.image.covers and r.weak_and_full_mixfree
    assert (r.vertices, r.joins) == (2, 0)
    return r


def lost_mixfree():
    p, a = 1, 2
    x = paired([('&', p, -p), -p, p, a, -a],
               [(0, 0), (1,), (0, 1), (2,), (3,), (4,)], [(0, 2)])
    y = paired([('|', -p, p)], [(0, 0), (0, 1)])
    assert all(recognize(t).weak_and_full_mixfree for t in (x, y))
    assert (recognize(x).lkstar_mixes, recognize(y).lkstar_mixes) == (1, 0)
    z = principal(paired([p, -p, a, -a], [(0,), (1,), (2,), (3,)]),
                  paired([-p, p], [(0,), (1,)]),
                  paired([-p, p], [(0,), (1,)]), (0, 2, 3, 1))
    r = recognize(z)
    assert z.seq == (-p, p, a, -a)
    assert r.image.lkstar and not r.weak_and_full_mixfree
    assert (r.vertices, r.joins, r.lkstar_mixes) == (4, 0, 1)
    return r


def linked_witnesses():
    p, q = 1, 2
    x = paired([('&', p, q), ('&', -p, -p), -q, -q],
               [(0, 0), (1, 0), (0, 1), (2,), (0, 0), (1, 1), (0, 1), (3,)],
               [(0, 2), (4, 6), (1, 5)])
    y = paired([('|', -p, -q), p, q], [(0, 0), (1,), (0, 1), (2,)])
    assert (recognize(x).lkstar_mixes, recognize(y).lkstar_mixes) == (0, 1)
    # The mates of the p witnesses are joined by the context tensor.
    assert frozenset((x.mate[0], x.mate[4])) in x.edges

    # Resolve each marked tensor under the context, with its own copy of Y.
    # Rebuild the context tensor and merge copies of the p and q roots.
    target = (('&', -p, -p), -q, -q, p, q)
    site, mate, ends = {}, {}, []
    for i in (0, 1):
        part = principal(paired([p, -p], [(0,), (1,)]),
                         paired([q, -q], [(0,), (1,)]),
                         paired([-p, -q, p, q], [(0,), (2,), (1,), (3,)]),
                         (0, 2, 3, 1))
        assert part.seq == (-p, -q, p, q) and not part.edges
        slots = [(0, i), (1 + i,), (3,), (4,)]
        for u, (z,) in part.site.items():
            site[i, u] = slots[z]
            mate[i, u] = (i, part.mate[u])
        end, = part.fibre(0)
        ends.append((i, end))
    result = x._replace(seq=target, site=site, mate=mate,
                        edges=frozenset([frozenset(ends)]))
    r = recognize(result)
    assert (r.vertices, r.joins, r.lkstar_mixes) == (8, 1, 2)
    return r


if __name__ == '__main__':
    print('Lost coverage', lost_coverage())
    print('Lost Mix-free realization', lost_mixfree())
    print('Linked witnesses', linked_witnesses())

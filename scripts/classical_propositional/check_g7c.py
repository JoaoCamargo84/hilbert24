"""G7c. Finite graph-first checks independent of G7's proof generator."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

if __package__:
    from . import check_g7 as old
    from .g7c_image import check, recognize, decode, extract, sequentialize, T, F
else:
    import check_g7 as old
    from g7c_image import check, recognize, decode, extract, sequentialize, T, F


def graph_inputs(target, size):
    """Multisets of axiomatic colours and all possible proper homomorphic edge sets."""
    labels, links = target
    colours = [(v,) for v, a in labels.items() if a == T]
    colours += [(v, w) for v, a in labels.items() if isinstance(a, int) and a > 0
                for w, b in labels.items() if b == -a]
    for count in range(1, size+1):
        for chosen in combinations_with_replacement(colours, count):
            if sum(map(len, chosen)) > size:
                continue
            sites = {}
            classes = []
            for c in chosen:
                xs = tuple(range(len(sites), len(sites)+len(c)))
                sites.update(zip(xs, c))
                classes.append(xs)
            own = set(map(frozenset, classes))
            allowed = [frozenset((x, y)) for x, y in combinations(sites, 2)
                       if frozenset((x, y)) not in own and frozenset((sites[x], sites[y])) in links]
            for bits in product((0, 1), repeat=len(allowed)):
                yield sites, tuple(classes), {e for e, b in zip(allowed, bits) if b}


def round_trip(seq, data, result):
    rows = decode(seq, data)
    check(extract(rows) == (data[0], data[2]), "forest changed records or edges", seq, data)
    p = sequentialize(rows, data[1])
    m, c = old.typing(p, seq)
    proof_graph = old.drawing(p)
    old.validate(old.graph_of(seq), proof_graph)
    check(old.cp_key(proof_graph) == old.cp_key(data), "wrong class", seq, data)
    check(result.realizes(m) and not result.realizes(m+1), "wrong Mix", result, m)
    return c


def verify(seq, data):
    old.validate(old.graph_of(seq), data)
    r = recognize(seq, data)
    if r.accepted:
        return r, round_trip(seq, data, r)
    try:
        decode(seq, data)
    except AssertionError as exc:
        check(exc.args[0][0] in ("bad top slice", "one-sided tensor", "incomplete join",
                                 "unhit root"), "unexpected decoding failure", exc)
    else:
        raise AssertionError(("decoder accepted rejection", seq, data))
    return r, None


def singletons(paths, edges=()):
    return dict(enumerate(paths)), tuple((i,) for i in range(len(paths))), set(map(frozenset, edges))


def examples():
    l, r = (0, 0), (0, 1)
    cases = [
        ((T,), singletons([(0,), (0,)]), None, 0),
        ((old.TT,), singletons([l, r, r], [(0, 1), (0, 2)]), None, 1),
        ((old.TT,), singletons([l, r, l, r], [(0, 1), (2, 3)]), 1, 2),
        ((T, T), singletons([(0,), (1,)]), 1, 0),
        ((("|", T, F),), singletons([l]), 0, 0),
        ((("&", ("|", F, T), old.TT),),
         singletons([(0, 0, 1), (0, 1, 0), (0, 1, 1)] * 2,
                    [*combinations(range(3), 2), *combinations(range(3, 6), 2)]), 1, 4),
    ]
    for seq, data, k, j in cases:
        result, _ = verify(seq, data)
        check(result.covers and result.join_ok and result.unit_ok == (k is not None)
              and result.mixes == k and result.joins == j, seq, result)
        check(result.singles == len(data[0]) and result.pairs == 0, seq, result)
    for p, counts in zip(old.examples(), [(2, 2, 2), (2, 1, 1)]):
        result, _ = verify(old.PQ, old.drawing(p))
        check((result.pairs, result.singles, result.joins) == counts and result.mixes == 1,
              result, counts)
    print("G7c examples passed, including P/Q, K(1,2), two disjoint edges and nested copies.")


def compare(sequents, vertices, contraction_bound):
    stats = Counter()
    for seq in sequents:
        stats["sequents"] += 1
        target = old.graph_of(seq)
        proofs, expected, seen = {}, {}, set()
        for data in graph_inputs(target, vertices):
            stats["candidates"] += 1
            try:
                old.validate(target, data)
            except AssertionError as exc:
                check(exc.args[0][0] in ("skew lifting", "P4", "matching"), exc)
                continue
            stats["annals"] += 1
            key = old.cp_key(data)
            if key in seen:
                continue
            seen.add(key)
            stats["classes"] += 1
            test, c = verify(seq, data)
            for name in ("covers", "join_ok", "unit_ok"):
                if not getattr(test, name):
                    stats["fails_"+name] += 1
            if test.accepted:
                stats["reconstructed"] += 1
                if c <= contraction_bound:
                    expected[key] = test.mixes
                else:
                    stats["above_bound"] += 1
        ctx = tuple(((i,), a) for i, a in enumerate(seq))
        for k in range(contraction_bound+1):
            for p in old.derive(ctx, k):
                stats["proofs"] += 1
                m, c = old.typing(p, seq)
                data = old.drawing(p)
                old.validate(target, data)
                test = recognize(seq, data)
                check(test.realizes(m) and k == c, seq, p, test)
                if len(data[0]) <= vertices:
                    key = old.cp_key(data)
                    check(key in seen and proofs.setdefault(key, m) == m, seq, key, m)
        check(expected == proofs, seq, expected, proofs)
        stats["matched"] += len(proofs)
        old.derive.cache_clear()
    return stats


def main():
    examples()
    grid = (seq for leaves in range(1, 4) for seq in old.sequents(leaves))
    small = compare(grid, 4, 1)
    print("1..3 leaves, 1..4 vertices, <=4 colours, <=1 contraction", dict(small))
    check(small == Counter(sequents=884, candidates=7690, annals=2370, classes=2331,
                           reconstructed=504, fails_unit_ok=1527, proofs=10526,
                           matched=420, fails_covers=992, above_bound=84), small)
    more = [old.PQ, (old.TT, old.TT), (("&", old.TT, old.TT),),
            (("&", 1, 1), -1, -1), (("&", 1, -1), 1, -1),
            (("|", ("&", 1, T), ("&", -1, T)),)]
    larger = compare(more, 6, 1)
    print("six 4-leaf targets, 1..6 vertices, <=6 colours, <=1 contraction", dict(larger))
    check(larger == Counter(sequents=6, candidates=156613, annals=259, classes=136,
                            fails_covers=73, fails_unit_ok=90, reconstructed=25,
                            proofs=7354, matched=13, fails_join_ok=4, above_bound=12), larger)


if __name__ == "__main__":
    main()

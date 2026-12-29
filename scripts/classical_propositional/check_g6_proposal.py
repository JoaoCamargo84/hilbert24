"""Bounded checks for the G6 proposal. Run with python -B scripts/classical_propositional/check_g6_proposal.py.

The two searches are independent. Neither is a proof of sequentialization.
"""
from itertools import combinations

from lk_weak import hub, lit, neg, well_formed


def subsets(xs):
    for n in range(len(xs) + 1):
        yield from combinations(xs, n)


def connected_part(start, vertices, edges):
    seen = {start}
    while True:
        more = {v for e in edges if e <= vertices and e & seen for v in e}
        if more <= seen:
            return seen
        seen.update(more)


def join_ok(left, right, edges):
    """Each component of the induced graph must be a join across this cut."""
    todo = left | right
    while todo:
        part = connected_part(next(iter(todo)), todo, edges)
        a, b = left & part, right & part
        if not a or not b or any({x, y} not in edges for x in a for y in b):
            return False
        todo -= part
    return True


def check_bracketings():
    # The target has a positive triangle and three isolated negatives.
    # Each positive has its own isolated dual partner. These pairs are
    # axiomatic, properly coloured and nice for every graph in this search.
    p, q, r = {1, 2}, {3, 4}, {5}
    vertices = p | q | r
    label = {v: a for a, group in enumerate((p, q, r)) for v in group}
    allowed = [frozenset((a, b)) for a, b in combinations(sorted(vertices), 2)
               if label[a] != label[b]]
    total = annals = left = right = 0
    example = {frozenset(e) for e in [(1, 3), (2, 4), (1, 5), (2, 5), (3, 5), (4, 5)]}
    separated = False
    for choice in subsets(allowed):
        total += 1
        edges = set(choice)
        # On a triangle skew lifting means hitting both other labels.
        if any({label[v] for e in edges if u in e for v in e} != {0, 1, 2}
               for u in vertices):
            continue
        # Exactly the induced P4 has sorted degrees 1,1,2,2 on four vertices.
        if any(sorted(sum(v in e and e <= s for e in edges) for v in s)
               == [1, 1, 2, 2] for s in map(set, combinations(vertices, 4))):
            continue
        annals += 1
        l = join_ok(p | q, r, edges) and join_ok(p, q, edges)
        r_ok = join_ok(p, q | r, edges) and join_ok(q, r, edges)
        left += l
        right += r_ok
        if edges == example:
            separated = l and not r_ok
    assert separated
    assert (total, annals, left, right) == (256, 3, 3, 1)
    print(f"{total} labelled graphs, {annals} Annals proofs, ((pq)r) passes {left}, (p(qr)) passes {right}")

    # Check an actual LK* proof of the left bracketing with the selected edges.
    def ax(i):
        return ('ax', i, -i, lit(label[i]))

    a = ('and', 'a', 1, ax(1), 3, ax(3))
    b = ('and', 'b', 2, ax(2), 4, ax(4))
    t = ('and', 'root', 'c', ('C', 'c', 'a', 'b', ('mix', a, b)), 5, ax(5))
    t = ('C', 'np', -1, -2, ('C', 'nq', -3, -4, t))
    assert well_formed(t, any_c=False)
    seq, tips, edges = hub(t)
    assert seq == {'root': ('and', ('and', lit(0), lit(1)), lit(2)),
                   'np': neg(lit(0)), 'nq': neg(lit(1)), -5: neg(lit(2))}
    assert len(tips) == 10
    for v in vertices:
        wire = ('w', v, -v)
        assert tips[wire, 0] == ('root', ((0, 0), (0, 1), (1,))[label[v]])
        assert tips[wire, 1] == (('np', 'nq', -5)[label[v]], ())
    assert all(side == 0 for e in edges for _, side in e)
    assert {frozenset(w[1] for w, _ in e) for e in edges} == example
    print("LK* witness for ((pq)r) has the specified ten vertices and six edges")


def matching_count(vertices, edges):
    if not vertices:
        return 1
    x = min(vertices)
    return sum(matching_count(vertices - e, edges) for e in edges if x in e and e <= vertices)


def check_ports():
    for n in (1, 2, 3):
        vertices = set(range(2 * n))
        fixed = {frozenset((i, i + 1)) for i in range(0, 2 * n, 2)}
        optional = [frozenset(e) for e in combinations(sorted(vertices), 2)
                    if frozenset(e) not in fixed]
        total = unique = 0
        for choice in subsets(optional):
            total += 1
            edges = fixed.union(choice)
            if matching_count(vertices, edges) == 1:
                unique += 1
                assert any(u + 1 not in connected_part(u, vertices, edges - {frozenset((u, u + 1))})
                           for u in range(0, 2 * n, 2))
        print(f"{2 * n} ports, {total} graphs, {unique} with a unique matching, each with a matched bridge")


if __name__ == "__main__":
    check_bracketings()
    check_ports()

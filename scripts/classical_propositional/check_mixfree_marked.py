"""Explicit local paths from docs/classical/propositional/local-moves.md §5. Run from the repository root."""
import lk_weak as w


STAR = ("star",)
P = ("ax", "p", "n", w.lit(0))
Q = ("ax", "r", "s", w.lit(1))


def wk(x, a, t):
    return ("W", x, a, t)


def pair(x, p, q):
    return ("and", x, x+"0", p, x+"1", q)


def join(x, f, p, q):
    return pair(x, wk(x+"0", f[1], p), wk(x+"1", f[2], q))


def reductions(t):
    for path, node in w.positions(t):
        for rule, u in w.local_moves(node, {"O1", "O2", "M1", "M4"}, w.Fresh(),
                                     any_c=False, grow=False):
            yield rule, w.replace(t, path, u)
        if node[0] != "and":
            continue
        _, x, i, l, j, r = node
        if l[0] == r[0] == "W" and l[1] == i and r[1] == j:
            f = ("and", l[2], r[2])
            if l[3] == STAR:
                yield "left", w.replace(t, path, wk(x, f, r[3]))
            if r[3] == STAR:
                yield "right", w.replace(t, path, wk(x, f, l[3]))
        if l[0] == "and":
            _, y, a, u, b, v = l
            if i in w.conclusion(u, any_c=False):
                yield "aa00", w.replace(t, path, ("and", y, a, ("and", x, i, u, j, r), b, v))
            if i in w.conclusion(v, any_c=False):
                yield "aa01", w.replace(t, path, ("and", y, a, u, b, ("and", x, i, v, j, r)))


def check(start, *edges):
    seq = w.conclusion(start, any_c=False)
    prev = start
    for rule, t in [(None, start), *edges]:
        assert w.well_formed(t, any_c=False) and not w.count_rule(t, "mix")
        assert all(n[0] != "ax" or n[3][0] == "lit" for _, n in w.positions(t))
        assert w.conclusion(t, any_c=False) == seq and w.cp_iso(start, t)
        if rule:
            assert ((rule, t) in reductions(prev) or (rule, prev) in reductions(t)), rule
        prev = t
    print(f"{len(edges)+1} vertices, {len(edges)} verified edges")


def first():
    a, b = w.lit(2), w.lit(1)
    ax = ("ax", "x1", "q", b)
    left = wk("x0", a, P)
    f = ("and", a, b)
    start = pair("x", left, ax)
    end = wk("x", f, wk("q", w.neg(b), P))
    for t in (start, end):
        _, ends, edges = w.hub(t)
        assert set(ends.values()) == {("p", ()), ("n", ())} and not edges
        assert w.eps(t) == P
    assert w.gc(start) == w.gc(end)
    check(start,
          ("M1", pair("x", left, ("mark", "x1", ax))),
          ("M4", pair("x", left, wk("x1", b, wk("q", w.neg(b), STAR)))),
          ("O1", pair("x", left, wk("q", w.neg(b), wk("x1", b, STAR)))),
          ("O1", wk("q", w.neg(b), join("x", f, P, STAR))),
          ("right", wk("q", w.neg(b), wk("x", f, P))),
          ("O1", end))


def rotate(f, g, swap):
    # Occurrence ids for the inputs of x persist through O2 in this model.
    def pack(t):
        return ("C", "x", "y", "z", t) if swap else t

    def end(p, q, name):
        return w.rename(join(name, f, p, q), {name: "x"})

    a, b = (STAR, P) if swap else (P, STAR)
    left = wk("y0", f[1], a)
    right = wk("y1", f[2], b)
    tail = wk("z1", g[2], Q)
    initial = [end(P, Q, "z"), ("O2", pack(wk("y", f, join("z", g, P, Q))))] if swap else [
        wk("y", f, join("z", g, P, Q))]
    edges = [("O1", pack(pair("z", wk("y", f, wk("z0", g[1], P)), tail))),
             ("O1", pack(join("z", g, wk("y", f, P), Q))),
             ("left" if swap else "right", pack(join("z", g, join("y", f, a, b), Q)))]
    if swap:
        inside = wk("z0", g[1], left)
        edges.extend([
            ("O1", pack(pair("z", pair("y", inside, right), tail))),
            ("aa00", pack(pair("y", pair("z", inside, tail), right))),
            ("O1", pack(pair("y", pair("z", wk("y0", f[1], wk("z0", g[1], a)), tail), right))),
            ("O1", pack(join("y", f, join("z", g, a, Q), P))),
            ("left", pack(join("y", f, wk("z", g, Q), P))),
            ("O1", pack(pair("y", wk("z", g, wk("y0", f[1], Q)), right))),
            ("O1", pack(wk("z", g, join("y", f, Q, P)))),
            ("O2", end(Q, P, "y"))])
    else:
        inside = wk("z0", g[1], right)
        edges.extend([
            ("O1", pair("z", pair("y", left, inside), tail)),
            ("aa01", pair("y", left, pair("z", inside, tail))),
            ("O1", pair("y", left, pair("z", wk("y1", f[2], wk("z0", g[1], b)), tail))),
            ("O1", join("y", f, P, join("z", g, b, Q))),
            ("left", join("y", f, P, wk("z", g, Q))),
            ("O1", pair("y", left, wk("z", g, wk("y1", f[2], Q)))),
            ("O1", wk("z", g, join("y", f, P, Q)))])
    check(*initial, *edges)


if __name__ == "__main__":
    first()
    same = ("and", w.lit(2), w.lit(2))
    diff = ("and", w.lit(2), w.lit(3))
    rotate(same, same, True)
    rotate(diff, diff, True)
    rotate(diff, same, False)

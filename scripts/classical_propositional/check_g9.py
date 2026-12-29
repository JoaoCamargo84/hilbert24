"""Finite checks for G9 (docs/classical/propositional/experiments.md).

Run from the repository root:  python -B scripts/classical_propositional/check_g9.py

The model of scripts/classical_propositional/lk_weak.py names occurrences by identifiers. Address transport is not
checked here. Every edge is checked independently of the rule that made it: both sides are
well-formed, they have the same conclusion and isomorphic CP‡ drawings.

* G9a/b: random instances of the linear rules without ∗, two negative controls, and
  explicit star-free paths to the collected form, each edge found in the family.
* G9c: the raw exchange at widths 2, 3, 4 with its transport control, random raw
  exchanges between two dead copies, the same swap in a live hole as a negative control,
  and the deletion of a dead conjunct whose only other occurrence is a literal.
* G9d: directed search without M3 from the Lean counterexample and from every small LK*W
  proof, and separate runs with M3 and with reverse M1, M2 or M4.

The searches concern the fixed rules below. They say nothing about other families of
schemes; the statements over all families are the Lean theorems.
"""
from collections import Counter, deque
import random
import time

if __package__:
    from . import lk_weak as w
else:
    import lk_weak as w

SEED = 9
STAR = ('star',)
lit, neg = w.lit, w.neg


def sound(p, q):
    """The independent edge check."""
    try:
        return w.conclusion(p) == w.conclusion(q) and w.cp_iso(p, q)
    except (ValueError, KeyError):
        return False


def has(d, kind):
    return any(x[0] == kind for _, x in w.positions(d))


# --------------------------------------------------------------------------- G9a, G9b

LINEAR = {'O1', 'O2', 'O3', 'O4', 'M1', 'M2', 'M3'}


def dax(x, y, F):
    return ('mark', x, ('ax', x, y, F))


def linear_extra(d, name, fresh, rng):
    """An instance of one of the linear rules that replace M4 and M5."""
    F, G = lit(rng.choice('ab'), rng.random() < .5), lit(rng.choice('ab'), rng.random() < .5)
    x, y, a, b = (fresh() for _ in range(4))
    if name == 'flip':
        return ('mark', y, ('ax', x, y, F)), dax(x, y, F)
    if name == 'exch':
        return (('W', a, G, ('W', b, neg(G), dax(x, y, F))),
                ('W', x, F, ('W', y, neg(F), dax(a, b, G))))
    if name == 'absorb':
        return ('mix', dax(x, y, F), d), ('W', x, F, ('W', y, neg(F), d))
    e = w.rand_proof(rng, 3, fresh)
    i, j = (rng.choice(sorted(w.conclusion(t), key=repr)) for t in (d, e))
    o = fresh()
    if name == 'm6R':
        return (('and', o, i, ('mark', i, d), j, e),
                ('and', o, i, ('mark', i, d), j, ('mark', j, e)))
    if name == 'm6L':
        return (('and', o, i, d, j, ('mark', j, e)),
                ('and', o, i, ('mark', i, d), j, ('mark', j, e)))
    if name == 'BAD':  # a second conjunct marked beside a live one
        return ('and', o, i, d, j, e), ('and', o, i, d, j, ('mark', j, e))
    raise ValueError(name)


def linear_rules(stats, draws=60):
    rng, fresh = random.Random(SEED), w.Fresh('lin')
    for name in ('flip', 'exch', 'absorb', 'm6R', 'm6L'):
        for _ in range(draws):
            p, q = linear_extra(w.rand_proof(rng, 3, fresh), name, fresh, rng)
            c, c2 = w.same_context(rng, p, q, 2, fresh, any_c=False)
            assert sound(p, q), (name, p, q)
            assert sound(c, c2), (name, 'context', c, c2)
            stats['linear rule', name] += 1
    for name in sorted(LINEAR):
        while stats['linear rule', name] < draws:
            r = w.instance(name, rng, fresh, any_c=False)
            if r is None or has(r[0], 'star') or has(r[1], 'star'):
                continue
            assert sound(*r), (name, r)
            stats['linear rule', name] += 1
    for name in ('m6', 'coarse excision'):
        for _ in range(draws):
            r = (linear_extra(w.rand_proof(rng, 3, fresh), 'BAD', fresh, rng) if name == 'm6'
                 else w.instance('BAD', rng, fresh, any_c=False))
            stats['negative control rejected', name] += not sound(*r)
        assert stats['negative control rejected', name] > 0


def linear_moves(d, fresh):
    """One step of the linear family anywhere in d, in either direction."""
    for path, x in w.positions(d):
        out = list(w.local_moves(x, LINEAR, fresh, any_c=False))
        if x[0] == 'mark' and x[2][0] == 'ax' and x[1] in x[2][1:3]:
            a = x[2]
            o = a[2] if x[1] == a[1] else a[1]
            out.append(('flip', ('mark', o, a)))
        if x[0] == 'W' and x[3][0] == 'W' and x[3][2] == neg(x[2]):
            r = x[3][3]
            F, G = x[2], None
            if r[0] == 'mark' and r[2][0] == 'ax' and r[1] in r[2][1:3]:
                a = r[2]
                G = a[3]
                out.append(('exch', ('W', a[1], G, ('W', a[2], neg(G), dax(x[1], x[3][1], F)))))
            out.append(('absorb', ('mix', dax(x[1], x[3][1], F), r)))
        if x[0] == 'mix':
            for i in (1, 2):
                m, r = x[i], x[3 - i]
                if m[0] == 'mark' and m[2][0] == 'ax' and m[1] in m[2][1:3]:
                    a = m[2]
                    out.append(('absorb', ('W', a[1], a[3], ('W', a[2], neg(a[3]), r))))
        if x[0] == 'and':
            for i, j, l, k in ((3, 5, 2, 4), (5, 3, 4, 2)):
                if x[i][0] == 'mark' and x[i][1] == x[l]:
                    if x[j][0] == 'mark' and x[j][1] == x[k]:
                        out.append(('m6', w.set_child(x, j, x[j][2])))
                    else:
                        out.append(('m6', w.set_child(x, j, ('mark', x[k], x[j]))))
        for name, new in out:
            yield name, w.replace(d, path, new)


def bfs(start, goal, moves, cap, limit, check=False):
    """Breadth-first search. Returns the path length or None, and the log of the run."""
    keep, fresh = frozenset(w.conclusion(start)), w.Fresh('bfs')
    key = w.canon(start, keep)
    seen, queue = {key}, deque([(start, 0)])
    log = Counter(cap=cap, limit=limit, states=1, start=w.nodes(start), width=len(keep))
    target = w.target_key(goal, keep)
    while queue:
        d, n = queue.popleft()
        log['expanded'] += 1
        log['depth'] = max(log['depth'], n)
        if w.target_key(d, keep) == target:
            log['frontier'] = len(queue)
            return n, log
        for _, e in moves(d, fresh):
            log['edges'] += 1
            if w.nodes(e) > cap:
                log['pruned by size'] += 1
                continue
            k = w.canon(e, keep)
            if k in seen:
                continue
            if check:
                assert sound(d, e), (d, e)
                log['edges checked'] += 1
            if len(seen) >= limit:
                log['frontier'] = len(queue)
                log['stopped at limit'] = 1
                return None, log
            seen.add(k)
            log['states'] += 1
            queue.append((e, n + 1))
    return None, log


def star_free_path(disj):
    """An explicit path without ∗ from the conjunction with a dead branch to the collected
    form, as in LKStarG9LinearSlide.lean: the rule stack of the live axiom is duplicated by
    O2 backwards, the weakened copy goes to the dead branch, exch turns the dead branch
    into weakenings and absorb removes what is left."""
    e, d, c = lit('e'), lit('d'), lit('c')
    D = ('ax', 'u', 'v', c) if disj else ('ax', 'b', 'r', c)
    lid = (lambda t: ('or2', 'b', 'u', 'v', t)) if disj else (lambda t: t)
    G = ('or', c, neg(c)) if disj else c
    F = ('and', e, G)

    def conj(r, p='p', q='q'):
        return ('and', 'x', 'a', ('W', 'a', e, ('ax', p, q, d)), 'b', r)

    def ctr(t):
        return ('C', 'p', 'p2', 'p3', ('C', 'q', 'q2', 'q3', t))
    wp = lambda t: ('W', 'p2', d, t)
    wq = lambda t: ('W', 'q2', neg(d), t)
    x3 = lambda r: conj(r, 'p3', 'q3')
    k = lid(('mark', D[1], D))
    path = [conj(lid(D)), conj(('mark', 'b', lid(D)))]
    if disj:
        path += [conj(lid(('mark', 'u', ('mark', 'v', D)))),
                 conj(lid(('mark', 'u', ('mark', 'u', D)))), conj(k)]
    m = ('mark', D[1], D)
    o = lambda t: ('C', 'p', 'p2', 'p3', t)
    i = lambda t: ('C', 'q', 'q2', 'q3', t)
    path += [o(wp(conj(k, 'p3'))), o(wp(i(wq(x3(k))))), ctr(wp(wq(x3(k)))),
             ctr(wp(x3(wq(k)))), ctr(x3(wp(wq(k))))]
    if disj:
        path += [ctr(x3(wp(lid(wq(m))))), ctr(x3(lid(wp(wq(m)))))]
    dead = ('mark', 'p2', ('ax', 'p2', 'q2', d))
    ax = ('ax', 'p3', 'q3', d)
    if disj:
        path += [ctr(x3(lid(('W', 'u', c, ('W', 'v', neg(c), dead))))),
                 ctr(x3(('or1', 'b', c, 'v', ('W', 'v', neg(c), dead)))),
                 ctr(x3(('W', 'b', G, dead)))]
        out = lambda t: t
    else:
        path += [ctr(x3(('W', 'b', c, ('W', 'r', neg(c), dead)))),
                 ctr(x3(('W', 'r', neg(c), ('W', 'b', c, dead)))),
                 ctr(('W', 'r', neg(c), x3(('W', 'b', c, dead))))]
        out = lambda t: ('W', 'r', neg(c), t)
    top = lambda t: out(('W', 'x', F, t))
    path += [ctr(top(('mix', ax, dead))), ctr(top(wp(wq(ax))))]
    # the weakenings of the copies return to their contractions
    path += [('C', 'p', 'p2', 'p3', ('C', 'q', 'q2', 'q3', t)) for t in
             ([out(wp(('W', 'x', F, wq(ax))))] + ([] if disj else [wp(top(wq(ax)))])
              + [wp(out(wq(('W', 'x', F, ax))))] + ([] if disj else [wp(wq(top(ax)))]))]
    path += [o(wp(i(wq(top(('ax', 'p3', 'q3', d)))))), o(wp(top(('ax', 'p3', 'q', d)))),
             top(('ax', 'p', 'q', d))]
    return path


def star_free_paths(logs):
    for name, disj in (('dead axiom', False), ('killing conjunction', True)):
        path, fresh = star_free_path(disj), w.Fresh('path')
        keep = frozenset(w.conclusion(path[0]))
        steps = 0
        for p, q in zip(path, path[1:]):
            assert sound(p, q), (name, p, q)
            assert not has(q, 'star')
            k = w.canon(q, keep)
            if k != w.canon(p, keep):
                steps += 1
                assert any(w.canon(e, keep) == k for _, e in linear_moves(p, fresh)), (name, p, q)
        assert w.target_key(path[-1], keep) == w.target_key(w.gc(path[0]), keep)
        logs['star-free path, ' + name] = (steps, Counter(
            start=w.nodes(path[0]), largest=max(map(w.nodes, path)), width=len(keep)))


# --------------------------------------------------------------------------- G9c

def raw_swap(d, a, b):
    """Exchange two occurrences where an axiom or a weakening produces them. The rules
    below still consume the old ones, as after a raw substitution of stored addresses."""
    f = lambda x: b if x == a else a if x == b else x
    if d[0] == 'ax':
        return ('ax', f(d[1]), f(d[2]), d[3])
    if d[0] == 'W':
        return ('W', f(d[1]), d[2], raw_swap(d[3], a, b))
    for i in w.CHILD[d[0]]:
        d = w.set_child(d, i, raw_swap(d[i], a, b))
    return d


def sources(d, z):
    """Occurrences above z that an axiom or a weakening produces, with their formulas."""
    parents, out = {}, {}
    for _, x in w.positions(d):
        if x[0] == 'ax':
            out[x[1]], out[x[2]] = x[3], neg(x[3])
        elif x[0] == 'W':
            out[x[1]] = x[2]
        for i in w.inputs(x):
            parents[i] = x[1]

    def above(y):
        while y != z and y in parents:
            y = parents[y]
        return y == z
    return {y: F for y, F in out.items() if above(y)}


def raw_widths(stats):
    for m in (2, 3, 4):
        s, s2, h, h2 = w.raw_transposition_pair(m, m)
        assert raw_swap(h, 'i', 'j') == h2
        assert w.well_formed(s, any_c=False) and w.well_formed(s2, any_c=False)
        assert w.conclusion(s) == w.conclusion(w.pi_y(m, m)) and sound(s, s2)
        assert w.clq(s, m) and not w.clq(s2, m)
        assert not w.iso(w.lax(h), w.lax(h2))
        moved = w.rename(s, {'i': 'j', 'j': 'i'})
        assert sound(s, moved) and w.clq(moved, m)
        stats['raw width', m] = w.nodes(s)


def insert(rng, d, x, F):
    """d with a weakening of x at a random position."""
    path, y = rng.choice([p for p in w.positions(d) if p[1] != STAR])
    return w.replace(d, path, ('W', x, F, y))


def two_copies(rng, fresh):
    """A hole with two occurrences of one formula and a source above each to exchange."""
    B = rng.choice([('and', lit('a'), lit('b')), ('or', lit('a'), lit('b')), lit('a')])

    def copy(base):
        """A proof of a new occurrence of B, built around the proof base."""
        def leaf(F, d):
            j = fresh()
            if d is not None and rng.random() < .6:
                return j, insert(rng, d, j, F)
            a = ('ax', j, fresh(), F)
            return j, a if d is None else ('mix', d, a)
        if B[0] == 'lit':
            return leaf(B, base)
        i = fresh()
        j, l = leaf(B[1], base)
        if B[0] == 'or':
            k, l = leaf(B[2], l)
            return i, ('or2', i, j, k, l)
        k, r = leaf(B[2], None)
        return i, ('and', i, j, l, k, r)
    i, h = copy(None)
    j, h = copy(h)
    pairs = [(a, b) for a, F in sorted(sources(h, i).items(), key=repr)
             for b, G in sorted(sources(h, j).items(), key=repr) if F == G]
    return (h, i, j, *rng.choice(pairs)) if pairs else None


def raw_exchange(stats, draws=300):
    rng, fresh = random.Random(SEED), w.Fresh('raw')
    while stats['raw exchange', 'instances'] < draws:
        r = two_copies(rng, fresh)
        if r is None:
            stats['raw exchange', 'no pair'] += 1
            continue
        h, i, j, a, b = r
        h2 = raw_swap(h, a, b)
        if not w.well_formed(h2):  # the second side must be a proof
            stats['raw exchange', 'second side ill-formed'] += 1
            continue
        side = rng.random() < .5
        A, o = w.rand_formula(rng, 1), fresh()
        o2, o3 = fresh(), fresh()

        def dead(x, z, rho, t):
            u = fresh()
            wk = ('W', u, A, rho)
            return ('and', x, u, wk, z, t) if side else ('and', x, z, t, u, wk)
        r1, r2 = w.rand_proof(rng, 1, fresh), w.rand_proof(rng, 1, fresh)
        n = fresh.n
        p = ('C', o, o2, o3, dead(o2, i, r1, dead(o3, j, r2, h)))
        fresh.n = n
        q = ('C', o, o2, o3, dead(o2, i, r1, dead(o3, j, r2, h2)))
        assert w.well_formed(p) and w.well_formed(q), (p, q)
        assert sound(p, q), (p, q)
        stats['raw exchange', 'instances'] += 1
        stats['raw exchange', 'drawing of the hole changed'] += not w.iso(w.lax(h), w.lax(h2))
        # without the dead conjuncts the exchange is not sound
        stats['raw exchange', 'live hole rejected'] += not sound(h, h2)
    assert stats['raw exchange', 'live hole rejected'] > 0


def raw_deletion(stats, draws=150):
    """r_delT and r_delF: a hole with conclusion B, l beside a weakening over ∗."""
    rng, fresh = random.Random(SEED), w.Fresh('del')
    while stats['raw deletion', 'instances'] < draws:
        h = w.rand_proof(rng, 5, fresh, any_c=True)
        c = w.conclusion(h)
        lits = [x for x in c if c[x][0] == 'lit']
        if len(c) != 2 or not lits:
            continue
        z = rng.choice(sorted(lits, key=repr))
        y, = set(c) - {z}
        o, u, A = fresh(), fresh(), w.rand_formula(rng, 1)
        wk = ('W', u, A, STAR)
        p, F = ((('and', o, u, wk, y, h), ('and', A, c[y])) if rng.random() < .5
                else (('and', o, y, h, u, wk), ('and', c[y], A)))
        assert sound(p, ('W', o, F, ('W', z, c[z], STAR))), p
        stats['raw deletion', 'instances'] += 1


# --------------------------------------------------------------------------- G9d

def directed(x, m3=False):
    """The rules of LRule' (LKStarFNoM3.lean) at the root of x, from left to right."""
    k, out = x[0], []
    if k in ('or2', 'or0', 'or1', 'C', 'W') and x[-1][0] == 'W' and x[-1][1] not in w.inputs(x):
        v = x[-1]
        out.append(('W', v[1], v[2], x[:-1] + (v[3],)))
    if k in ('and', 'mix'):
        for i in w.CHILD[k]:
            v = x[i]
            if v[0] == 'W' and v[1] not in w.inputs(x):
                out.append(('W', v[1], v[2], w.set_child(x, i, v[3])))
    if k in ('C', 'or2', 'or0', 'or1') and x[4][0] == 'W' and x[4][1] in w.inputs(x):
        v = x[4]
        if k == 'C':
            out.append(w.rename(v[3], {x[3] if v[1] == x[2] else x[2]: x[1]}))
        elif k == 'or2':
            out.append(('or1', x[1], v[2], x[3], v[3]) if v[1] == x[2]
                       else ('or0', x[1], x[2], v[2], v[3]))
        elif k == 'or0':
            out.append(('W', x[1], ('or', v[2], x[3]), v[3]))
        else:
            out.append(('W', x[1], ('or', x[2], v[2]), v[3]))
    if k == 'and':
        l, r = x[3], x[5]
        lw, rw = l[0] == 'W' and l[1] == x[2], r[0] == 'W' and r[1] == x[4]
        if lw and rw:
            out.append(('W', x[1], ('and', l[2], r[2]), ('mix', l[3], r[3])))
        if lw:
            out.append(w.set_child(x, 5, ('mark', x[4], r)))
        if rw:
            out.append(w.set_child(x, 3, ('mark', x[2], l)))
    if k == 'mix':
        out += [x[3 - i] for i in (1, 2) if x[i] == STAR]
    if k == 'mark':
        z, r = x[1], x[2]
        rk = r[0]
        if rk == 'mark':
            out.append(r if r[1] == z else ('mark', r[1], ('mark', z, r[2])))
        elif rk in ('or2', 'or0', 'or1', 'C'):
            t = r[4]
            for i in reversed(w.inputs(r)) if r[1] == z else [z]:
                t = ('mark', i, t)
            out.append(r[:4] + (t,))
        elif rk == 'W':
            if r[1] != z:
                out.append(('W', r[1], r[2], ('mark', z, r[3])))
            elif m3:
                out.append(r)
        elif rk == 'and' and r[1] == z:
            out.append(('and', z, r[2], ('mark', r[2], r[3]), r[4], ('mark', r[4], r[5])))
        elif rk in ('and', 'mix'):
            for i in w.CHILD[rk]:
                if z in w.conclusion(r[i]) and z not in w.inputs(r):
                    out.append(w.set_child(r, i, ('mark', z, r[i])))
        elif rk == 'ax':
            out.append(('W', r[1], r[3], ('W', r[2], neg(r[3]), STAR)))
    return out


def directed_moves(m3):
    def moves(d, fresh):
        for path, x in w.positions(d):
            for new in directed(x, m3):
                yield 'directed', w.replace(d, path, new)
    return moves


def reverse_moves(names):
    """The control: directed steps, and the rules `names` also from right to left. The
    reverse of a rule is found by listing both directions and testing the directed one."""
    down = directed_moves(False)

    def moves(d, fresh):
        yield from down(d, fresh)
        keep = frozenset(w.conclusion(d))
        here = w.canon(d, keep)
        for name, e in w.neighbours(d, set(names), fresh, any_c=True):
            if any(w.canon(g, keep) == here for _, g in down(e, fresh)):
                yield name, e
    return moves


def lean_tree():
    """NoM3.tree of LKStarG9Directed.lean: ∧(W[e] ax(d, d̄), ∨ ax(y, ȳ))."""
    return ('and', 'x', 'a', ('W', 'a', lit('e'), ('ax', 'p', 'q', lit('d'))),
            'b', ('or2', 'b', 'u', 'v', ('ax', 'u', 'v', lit('y'))))


def ordinary_reached(start, cap):
    """Mark-free and star-free trees that directed moves reach from start."""
    keep, fresh, step = frozenset(w.conclusion(start)), w.Fresh('o'), directed_moves(False)
    seen, queue, out = {w.canon(start, keep)}, [start], 0
    while queue:
        d = queue.pop()
        out += not has(d, 'mark') and not has(d, 'star')
        for _, e in step(d, fresh):
            k = w.canon(e, keep)
            if w.nodes(e) <= cap and k not in seen:
                seen.add(k)
                queue.append(e)
    return out


def directed_collection(stats, logs, extra=6, size=5):
    d = lean_tree()
    cap = w.nodes(d) + extra
    n, log = bfs(d, w.gc(d), directed_moves(False), cap, 10 ** 6, check=True)
    assert n is None and not log['stopped at limit']
    logs['directed without M3'] = (n, log)
    assert ordinary_reached(d, cap) == 1
    n, log = bfs(d, w.gc(d), directed_moves(True), cap, 10 ** 6, check=True)
    assert n is not None
    logs['directed with M3'] = (n, log)
    for names in (('M1',), ('M2',), ('M4',), ('M1', 'M2')):
        n, log = bfs(d, w.gc(d), reverse_moves(names), w.nodes(d) + 3, 20000, check=True)
        logs['control, reverse ' + ' and '.join(names)] = (n, log)
    # every small LK*W proof
    for m, p in w.small_derivations(size):
        if w.target_key(p, frozenset(w.conclusion(p))) == \
                w.target_key(w.gc(p), frozenset(w.conclusion(p))):
            stats['small proofs', 'collected already'] += 1
            continue
        n, log = bfs(p, w.gc(p), directed_moves(False), m + 4, 10 ** 6)
        assert not log['stopped at limit']
        stats['small proofs', 'reached' if n is not None else 'not reached'] += 1
        stats['small proofs', 'states'] += log['states']
        stats['small proofs', 'pruned by size'] += log['pruned by size']
        n3, _ = bfs(p, w.gc(p), directed_moves(True), m + 4, 10 ** 6)
        assert n3 is not None, p
        if n is None:
            stats['not reached, size', m] += 1


def main():
    stats, logs = Counter(), {}
    t = time.time()
    linear_rules(stats)
    star_free_paths(logs)
    raw_widths(stats)
    raw_exchange(stats)
    raw_deletion(stats)
    directed_collection(stats, logs)
    for k, v in stats.items():
        print(f'{k[0]}: {k[1]}: {v}')
    for name, (n, log) in logs.items():
        print(f'{name}: {"path of length " + str(n) if n is not None else "not found"}; '
              + ', '.join(f'{k} {v}' for k, v in log.items()))
    print(f'G9 checks passed (seed {SEED}, {time.time() - t:.0f} s)')


if __name__ == '__main__':
    main()

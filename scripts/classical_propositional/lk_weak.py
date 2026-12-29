"""Model of LK*W^DE with marks and the empty proof, for the G5 documents.
Python 3.10+, standard library only (plus scripts/classical_propositional/lkstar.py for the G4 bridge).

Specifications: G5_PROOF.md §1 (calculus, Ilax, hub, ε_S, gc), G5_LOCAL.md §§1, 3, 6
(moves O1–O5, M1–M5, marked calculus, Lemma R), G5_FULL.md §§1–4 (D, E, η, Lemma Nm),
G5_OBSTRUCTION.md (π^Y_s, Clq, local-replacement search). See docs/classical/propositional/experiments.md.

Representation. Occurrences are named by hashable identifiers instead of addresses.
`Ilax` never depends on addresses, and readdressing is renaming. Derivations are tuples:

  ('ax', p, q, A)           axiom: A at p, its dual at q. A compound = Extension E.
  ('W', x, A, r)            weakening
  ('or2', x, i0, i1, r)     ∨ with both inputs        ('or0', x, i0, B, r)  ∨₀
  ('or1', x, A, i1, r)      ∨₁                         ('C', x, i2, i3, r)   contraction
  ('and', x, i0, r1, i1, r2)                           ('mix', r1, r2)
  ('star',)                 the empty proof ∗          ('mark', x, r)        the mark †_x
  ('hole', name, seq)       an opaque subproof with conclusion seq (schematic search only)

Formulas: ('lit', atom, positive), ('and', A, B), ('or', A, B).
"""

from __future__ import annotations

import itertools
import random
from collections import Counter, deque

# --------------------------------------------------------------------------- formulas

def lit(a, pos=True):
    return ('lit', a, pos)


def neg(f):
    if f[0] == 'lit':
        return ('lit', f[1], not f[2])
    return ('or' if f[0] == 'and' else 'and', neg(f[1]), neg(f[2]))


def leaf_paths(f, path=()):
    if f[0] == 'lit':
        return [path]
    return leaf_paths(f[1], path + (0,)) + leaf_paths(f[2], path + (1,))


def sub(f, path):
    for d in path:
        f = f[1 + d]
    return f


def adjacent(f, u, v):
    """Two leaves of one formula are adjacent iff their lowest common ancestor is ∧."""
    if u == v:
        return False
    i = 0
    while i < min(len(u), len(v)) and u[i] == v[i]:
        i += 1
    return sub(f, u[:i])[0] == 'and'


def pure_conj(f):
    return f[0] == 'lit' or (f[0] == 'and' and pure_conj(f[1]) and pure_conj(f[2]))


def fsize(f):
    return 1 if f[0] == 'lit' else 1 + fsize(f[1]) + fsize(f[2])


# --------------------------------------------------------------------------- derivations

CHILD = {'W': (3,), 'or2': (4,), 'or0': (4,), 'or1': (4,), 'C': (4,), 'mark': (2,),
         'and': (3, 5), 'mix': (1, 2), 'ax': (), 'star': (), 'hole': ()}


def children(d):
    return [d[i] for i in CHILD[d[0]]]


def set_child(d, i, c):
    return d[:i] + (c,) + d[i + 1:]


def inputs(d):
    k = d[0]
    if k in ('or2', 'C'):
        return [d[2], d[3]]
    if k == 'or0':
        return [d[2]]
    if k == 'or1':
        return [d[3]]
    if k == 'and':
        return [d[2], d[4]]
    return []


def output(d):
    return d[1] if d[0] in ('W', 'or2', 'or0', 'or1', 'C', 'and') else None


def nodes(d):
    return 1 + sum(nodes(c) for c in children(d))


def positions(d, path=()):
    yield path, d
    for i in CHILD[d[0]]:
        yield from positions(d[i], path + (i,))


def at(d, path):
    for i in path:
        d = d[i]
    return d


def replace(d, path, new):
    if not path:
        return new
    i = path[0]
    return set_child(d, i, replace(d[i], path[1:], new))


def conclusion(d, any_c=True):
    """Conclusion sequent {id: formula}; raises ValueError if the term is ill-formed."""
    k = d[0]
    if k == 'ax':
        if d[1] == d[2]:
            raise ValueError('axiom ids')
        return {d[1]: d[3], d[2]: neg(d[3])}
    if k == 'star':
        return {}
    if k == 'hole':
        return dict(d[2])
    if k == 'mix':
        a, b = conclusion(d[1], any_c), conclusion(d[2], any_c)
        if a.keys() & b.keys():
            raise ValueError('mix ids')
        return {**a, **b}
    if k == 'and':
        a, b = conclusion(d[3], any_c), conclusion(d[5], any_c)
        if a.keys() & b.keys() or d[2] not in a or d[4] not in b:
            raise ValueError('and premises')
        A, B = a.pop(d[2]), b.pop(d[4])
        out = {**a, **b}
        if d[1] in out:
            raise ValueError('and output')
        out[d[1]] = ('and', A, B)
        return out
    c = conclusion(d[-1], any_c)
    if k == 'mark':
        if d[1] not in c:
            raise ValueError('mark')
        return c
    if k == 'W':
        if d[1] in c:
            raise ValueError('W output')
        c[d[1]] = d[2]
        return c
    if any(i not in c for i in inputs(d)):
        raise ValueError(f'{k} inputs')
    if k == 'or2':
        A, B = c.pop(d[2]), c.pop(d[3])
        F = ('or', A, B)
    elif k == 'or0':
        F = ('or', c.pop(d[2]), d[3])
    elif k == 'or1':
        F = ('or', d[2], c.pop(d[3]))
    else:  # C
        if d[2] == d[3]:
            raise ValueError('C copies')
        A, B = c.pop(d[2]), c.pop(d[3])
        if A != B or not (any_c or A[0] in ('lit', 'and')):
            raise ValueError('C formula')
        F = A
    if d[1] in c:
        raise ValueError(f'{k} output')
    c[d[1]] = F
    return c


def well_formed(d, any_c=True):
    try:
        conclusion(d, any_c)
        return True
    except (ValueError, KeyError):
        return False


def rename(d, m):
    """Rename occurrence identifiers by the dict m (readdressing)."""
    k = d[0]
    f = lambda x: m.get(x, x)
    if k == 'ax':
        return ('ax', f(d[1]), f(d[2]), d[3])
    if k == 'W':
        return ('W', f(d[1]), d[2], rename(d[3], m))
    if k == 'or2':
        return ('or2', f(d[1]), f(d[2]), f(d[3]), rename(d[4], m))
    if k == 'or0':
        return ('or0', f(d[1]), f(d[2]), d[3], rename(d[4], m))
    if k == 'or1':
        return ('or1', f(d[1]), d[2], f(d[3]), rename(d[4], m))
    if k == 'C':
        return ('C', f(d[1]), f(d[2]), f(d[3]), rename(d[4], m))
    if k == 'and':
        return ('and', f(d[1]), f(d[2]), rename(d[3], m), f(d[4]), rename(d[5], m))
    if k == 'mix':
        return ('mix', rename(d[1], m), rename(d[2], m))
    if k == 'mark':
        return ('mark', f(d[1]), rename(d[2], m))
    if k == 'hole':
        return ('hole', d[1], tuple(sorted(((f(x), F) for x, F in d[2]), key=repr)))
    return d


def ids(d):
    k = d[0]
    own = {'ax': [1, 2], 'W': [1], 'or2': [1, 2, 3], 'or0': [1, 2], 'or1': [1, 3],
           'C': [1, 2, 3], 'and': [1, 2, 4], 'mark': [1]}.get(k, [])
    out = [d[i] for i in own]
    if k == 'hole':
        out += [x for x, _ in d[2]]
    for c in children(d):
        out += ids(c)
    return out


def canon(d, keep):
    """Rename every identifier outside `keep` by order of first appearance."""
    m, n = {}, 0
    for x in ids(d):
        if x not in keep and x not in m:
            m[x] = ('i', n)
            n += 1
    return rename(d, m)


class Fresh:
    def __init__(self, tag='n'):
        self.tag, self.n = tag, 0

    def __call__(self):
        self.n += 1
        return (self.tag, self.n)


# --------------------------------------------------------------------------- η and Ilax

def eta(A, p, q):
    """The η-expansion of ax_A(p, q) (G5_FULL.md §1), with fresh internal identifiers."""
    if A[0] == 'lit':
        return ('ax', p, q, A)
    p0, p1, q0, q1 = ('η', p, 0), ('η', p, 1), ('η', q, 0), ('η', q, 1)
    if A[0] == 'and':
        return ('or2', q, q0, q1, ('and', p, p0, eta(A[1], p0, q0), p1, eta(A[2], p1, q1)))
    return ('or2', p, p0, p1, ('and', q, q0, eta(A[1], p0, q0), q1, eta(A[2], p1, q1)))


def ilax(d):
    """Token tracing (G5_PROOF.md §1.2) extended with ∗ and marks (G5_LOCAL.md §3.2).

    Returns (conclusion, tokens, edges, forced): tokens maps (wire, side) to
    (occurrence, leaf path); edges is a set of frozensets of two tokens; forced is the
    set of tokens whose trace passes through a marked occurrence."""
    k = d[0]
    if k == 'star':
        return {}, {}, set(), set()
    if k == 'ax':
        if d[3][0] != 'lit':
            return ilax(eta(d[3], d[1], d[2]))
        w = ('w', d[1], d[2])
        return {d[1]: d[3], d[2]: neg(d[3])}, {(w, 0): (d[1], ()), (w, 1): (d[2], ())}, set(), set()
    if k == 'hole':
        raise ValueError('ilax of a hole')
    if k == 'mix':
        c1, t1, e1, f1 = ilax(d[1])
        c2, t2, e2, f2 = ilax(d[2])
        return {**c1, **c2}, {**t1, **t2}, e1 | e2, f1 | f2
    if k == 'and':
        _, o, i0, r1, i1, r2 = d
        c1, t1, e1, f1 = ilax(r1)
        c2, t2, e2, f2 = ilax(r2)
        c = {**c1, **c2}
        A, B = c.pop(i0), c.pop(i1)
        c[o] = ('and', A, B)
        t = {**t1, **t2}
        left = [x for x, (oo, _) in t1.items() if oo == i0]
        right = [x for x, (oo, _) in t2.items() if oo == i1]
        for x in left:
            t[x] = (o, (0,) + t1[x][1])
        for x in right:
            t[x] = (o, (1,) + t2[x][1])
        return c, t, e1 | e2 | {frozenset((a, b)) for a in left for b in right}, f1 | f2
    c, t, e, f = ilax(d[-1])
    c, t = dict(c), dict(t)
    if k == 'mark':
        return c, t, e, f | {x for x, (oo, _) in t.items() if oo == d[1]}
    if k == 'W':
        c[d[1]] = d[2]
        return c, t, e, f
    o = d[1]
    if k == 'or2':
        A, B = c.pop(d[2]), c.pop(d[3])
        c[o], moved = ('or', A, B), {d[2]: (0,), d[3]: (1,)}
    elif k == 'or0':
        c[o], moved = ('or', c.pop(d[2]), d[3]), {d[2]: (0,)}
    elif k == 'or1':
        c[o], moved = ('or', d[2], c.pop(d[3])), {d[3]: (1,)}
    else:  # C
        A = c.pop(d[2])
        c.pop(d[3])
        c[o], moved = A, {d[2]: (), d[3]: ()}
    for x, (oo, p) in list(t.items()):
        if oo in moved:
            t[x] = (o, moved[oo] + p)
    return c, t, e, f


def hub(d):
    """CP‡: the largest closed sub-coupling of admissible wires (G5_LOCAL.md §3.2)."""
    c, t, e, f = ilax(d)
    alive = {x[0] for x in t if (x[0], 0) not in f and (x[0], 1) not in f}
    nb = {x: set() for x in t}
    for ed in e:
        a, b = tuple(ed)
        nb[a].add(b)
        nb[b].add(a)
    changed = True
    while changed:
        changed = False
        for w in sorted(alive, key=repr):
            for side in (0, 1):
                x = (w, side)
                o, p = t[x]
                F = c[o]
                if any(adjacent(F, p, y) and not any(
                        z[0] in alive and not (t[z][0] == o and adjacent(F, t[z][1], y))
                        for z in nb[x]) for y in leaf_paths(F)):
                    alive.discard(w)
                    changed = True
                    break
    toks = {x: t[x] for x in t if x[0] in alive}
    return c, toks, {ed for ed in e if all(x[0] in alive for x in ed)}


def lax(d):
    """The full Ilax coupling (no garbage collection), for checks that Ilax is unchanged."""
    c, t, e, _ = ilax(d)
    return c, t, e


def iso(h1, h2):
    """Isomorphism of couplings: a bijection of wires preserving token leaves and edges."""
    c1, t1, e1 = h1
    c2, t2, e2 = h2
    if c1 != c2:
        return False

    def groups(t):
        g = {}
        for w in {x[0] for x in t}:
            g.setdefault(tuple(sorted([t[(w, 0)], t[(w, 1)]], key=repr)), []).append(w)
        return g

    g1, g2 = groups(t1), groups(t2)
    if {k: len(v) for k, v in g1.items()} != {k: len(v) for k, v in g2.items()}:
        return False

    def side_order(t, w):
        return (0, 1) if repr(t[(w, 0)]) <= repr(t[(w, 1)]) else (1, 0)

    keys = sorted(g1, key=repr)

    def rec(i, m):
        if i == len(keys):
            tm = {}
            for a, b in m.items():
                sa, sb = side_order(t1, a), side_order(t2, b)
                tm[(a, sa[0])], tm[(a, sa[1])] = (b, sb[0]), (b, sb[1])
            return {frozenset(tm[x] for x in ed) for ed in e1} == e2
        for perm in itertools.permutations(g2[keys[i]]):
            if rec(i + 1, {**m, **dict(zip(g1[keys[i]], perm))}):
                return True
        return False

    return rec(0, {})


def cp_iso(d1, d2):
    return iso(hub(d1), hub(d2))


def pad_core(conc, core):
    """pad_Γ(I?(core)) of Theorem A as a coupling over the sequent conc."""
    if core is None:
        return conc, {}, set()
    c, t, e = lax(core)
    return conc, t, e


# --------------------------------------------------------------------------- ε and gc

def mixq(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return ('mix', a, b)


def eps(d, S=frozenset()):
    """ε_S of G5_PROOF.md §1.4 (read for LK*W^DE as in G5_FULL.md §3). None means 'none'."""
    S = frozenset(S)
    k = d[0]
    if k == 'ax':
        return None if (d[1] in S or d[2] in S) else d
    if k == 'W':
        return eps(d[3], S - {d[1]})
    if k in ('or2', 'or0', 'or1', 'C'):
        o, ins = d[1], inputs(d)
        S2 = (S - {o}) | (frozenset(ins) if o in S else frozenset())
        e = eps(d[-1], S2)
        if e is None:
            return None
        ce = conclusion(e)
        surv = [i for i in ins if i in ce]
        if not surv:
            return e
        if k == 'C':
            return ('C', o, d[2], d[3], e) if len(surv) == 2 else rename(e, {surv[0]: o})
        if k == 'or2':
            if len(surv) == 2:
                return ('or2', o, d[2], d[3], e)
            c = conclusion(d[-1])
            if surv == [d[2]]:
                return ('or0', o, d[2], c[d[3]], e)
            return ('or1', o, c[d[2]], d[3], e)
        return d[:-1] + (e,)
    if k == 'mix':
        c1 = frozenset(conclusion(d[1]))
        return mixq(eps(d[1], S & c1), eps(d[2], S - c1))
    if k == 'and':
        _, o, i0, r1, i1, r2 = d
        c1 = frozenset(conclusion(r1)) - {i0}
        c2 = frozenset(conclusion(r2)) - {i1}
        S1, S2 = S & c1, S & c2
        if o in S:
            return mixq(eps(r1, S1 | {i0}), eps(r2, S2 | {i1}))
        p1 = eps(r1, S1)
        if p1 is None or i0 not in conclusion(p1):
            return mixq(p1, eps(r2, S2 | {i1}))
        p2 = eps(r2, S2)
        if p2 is None or i1 not in conclusion(p2):
            return mixq(eps(r1, S1 | {i0}), p2)
        return ('and', o, i0, p1, i1, p2)
    raise ValueError(k)


def dead(d, S=frozenset()):
    conc = conclusion(d)
    e = eps(d, S)
    live = conclusion(e) if e is not None else {}
    return {x: F for x, F in conc.items() if x not in live}


def wstack(ws, core):
    for x, F in sorted(ws.items(), key=lambda kv: repr(kv[0]), reverse=True):
        core = ('W', x, F, core)
    return core


def gc(d):
    """gc(π) = W_{Γ⁻}(ε π), weakenings in increasing identifier order (outermost first)."""
    return wstack(dead(d), eps(d))


def bottom(d):
    """Split the maximal stack of weakenings at the root: ({id: F}, core)."""
    ws = {}
    while d[0] == 'W':
        ws[d[1]] = d[2]
        d = d[3]
    return ws, d


def target_key(d, keep):
    """Compare final forms up to the order of the final weakenings and internal names."""
    ws, core = bottom(d)
    return tuple(sorted(map(repr, ws.items()))), canon(core, keep)


# --------------------------------------------------------------------------- moves

ORDINARY = ('O1', 'O2', 'O3', 'O4', 'O5')
MARKED = ('M1', 'M2', 'M3', 'M4', 'M5')
THEOREM_L = ('O1', 'O2', 'O3', 'O4') + MARKED


def contractible(F, any_c):
    return any_c or F[0] in ('lit', 'and')


def local_moves(x, allowed, fresh, any_c=True, grow=True):
    """All replacements of the node x by one move of `allowed`, in either direction.
    Growth directions (introducing a contraction, a mark, a Mix with ∗) only if grow."""
    k = x[0]
    out = []
    A = allowed

    def add(name, new):
        if name in A:
            out.append((name, new))

    # O1: weakening past a rule that does not take its output as input
    if 'O1' in A:
        if k in ('W', 'or2', 'or0', 'or1', 'C') and x[-1][0] == 'W' and x[-1][1] not in inputs(x):
            w = x[-1]
            add('O1', ('W', w[1], w[2], x[:-1] + (w[3],)))
        if k in ('and', 'mix'):
            for i in CHILD[k]:
                if x[i][0] == 'W' and x[i][1] not in inputs(x):
                    w = x[i]
                    add('O1', ('W', w[1], w[2], set_child(x, i, w[3])))
        if k == 'W':
            r = x[3]
            if r[0] in ('W', 'or2', 'or0', 'or1', 'C'):
                add('O1', r[:-1] + (('W', x[1], x[2], r[-1]),))
            if r[0] in ('and', 'mix'):
                for i in CHILD[r[0]]:
                    add('O1', set_child(r, i, ('W', x[1], x[2], r[i])))
    # O2: contraction with a weakened copy
    if k == 'C' and x[4][0] == 'W' and x[4][1] in (x[2], x[3]):
        surv = x[3] if x[4][1] == x[2] else x[2]
        add('O2', rename(x[4][3], {surv: x[1]}))
    if grow and 'O2' in A and k not in ('star', 'mark'):
        c = conclusion(x)
        for o in sorted(c, key=repr):
            if contractible(c[o], any_c):
                i2, i3 = fresh(), fresh()
                add('O2', ('C', o, i2, i3, ('W', i2, c[o], rename(x, {o: i3}))))
    # O3: default disjunctions
    if k == 'or2' and x[4][0] == 'W':
        w = x[4]
        if w[1] == x[2]:
            add('O3', ('or1', x[1], w[2], x[3], w[3]))
        if w[1] == x[3]:
            add('O3', ('or0', x[1], x[2], w[2], w[3]))
    if k == 'or1':
        n = fresh()
        add('O3', ('or2', x[1], n, x[3], ('W', n, x[2], x[4])))
        if x[4][0] == 'W' and x[4][1] == x[3]:
            add('O3', ('W', x[1], ('or', x[2], x[4][2]), x[4][3]))
    if k == 'or0':
        n = fresh()
        add('O3', ('or2', x[1], x[2], n, ('W', n, x[3], x[4])))
        if x[4][0] == 'W' and x[4][1] == x[2]:
            add('O3', ('W', x[1], ('or', x[4][2], x[3]), x[4][3]))
    if k == 'W' and x[2][0] == 'or':
        n = fresh()
        add('O3', ('or0', x[1], n, x[2][2], ('W', n, x[2][1], x[3])))
        add('O3', ('or1', x[1], x[2][1], n, ('W', n, x[2][2], x[3])))
    # O4: weakened conjunction
    if k == 'and' and x[3][0] == 'W' and x[3][1] == x[2] and x[5][0] == 'W' and x[5][1] == x[4]:
        add('O4', ('W', x[1], ('and', x[3][2], x[5][2]), ('mix', x[3][3], x[5][3])))
    if k == 'W' and x[2][0] == 'and' and x[3][0] == 'mix':
        n0, n1 = fresh(), fresh()
        add('O4', ('and', x[1], n0, ('W', n0, x[2][1], x[3][1]), n1, ('W', n1, x[2][2], x[3][2])))
    # O5: axiom deletion at a weakened conjunct (forward direction only)
    if k == 'and':
        for wi, ai in ((3, 5), (5, 3)):
            w, a = x[wi], x[ai]
            win, ain = (x[2], x[4]) if wi == 3 else (x[4], x[2])
            if w[0] == 'W' and w[1] == win and a[0] == 'ax' and a[1] == ain and a[3][0] == 'lit':
                F = ('and', w[2], a[3]) if wi == 3 else ('and', a[3], w[2])
                add('O5', ('W', x[1], F, ('W', a[2], neg(a[3]), w[3])))
    # M1: marking at a dead conjunct
    if k == 'and':
        for wi, oi in ((3, 5), (5, 3)):
            win, oin = (x[2], x[4]) if wi == 3 else (x[4], x[2])
            if x[wi][0] == 'W' and x[wi][1] == win:
                other = x[oi]
                if other[0] == 'mark' and other[1] == oin:
                    add('M1', set_child(x, oi, other[2]))
                elif grow:
                    add('M1', set_child(x, oi, ('mark', oin, other)))
    # M2: moving marks
    if k == 'mark':
        z, r = x[1], x[2]
        rk = r[0]
        if rk in ('W', 'mark', 'or2', 'or0', 'or1', 'C') and output(r) != z and not (rk == 'mark' and r[1] == z):
            if z not in inputs(r):
                add('M2', r[:-1] + (('mark', z, r[-1]),))
        if rk == 'mark' and r[1] != z:
            add('M2', ('mark', r[1], ('mark', z, r[2])))
        if rk == 'mark' and r[1] == z:
            add('M2', r)  # idempotence
        if rk in ('and', 'mix') and output(r) != z:
            for i in CHILD[rk]:
                if z in conclusion(r[i]) and z not in inputs(r):
                    add('M2', set_child(r, i, ('mark', z, r[i])))
        if output(r) == z:
            if rk == 'or2':
                add('M2', r[:4] + (('mark', r[2], ('mark', r[3], r[4])),))
            elif rk == 'or0':
                add('M2', r[:4] + (('mark', r[2], r[4]),))
            elif rk == 'or1':
                add('M2', r[:4] + (('mark', r[3], r[4]),))
            elif rk == 'C':
                add('M2', r[:4] + (('mark', r[2], ('mark', r[3], r[4])),))
            elif rk == 'and':
                add('M2', ('and', r[1], r[2], ('mark', r[2], r[3]), r[4], ('mark', r[4], r[5])))
    # M2 reverse: a mark directly above a rule moves below it
    if k in ('W', 'mark', 'or2', 'or0', 'or1', 'C') and x[-1][0] == 'mark':
        m = x[-1]
        z = m[1]
        if z not in inputs(x) and not (k == 'mark' and x[1] == z):
            add('M2', ('mark', z, x[:-1] + (m[2],)))
    if k in ('and', 'mix'):
        for i in CHILD[k]:
            m = x[i]
            if m[0] == 'mark' and m[1] not in inputs(x):
                add('M2', ('mark', m[1], set_child(x, i, m[2])))
    if k in ('or2', 'C') and x[4][0] == 'mark' and x[4][2][0] == 'mark':
        if {x[4][1], x[4][2][1]} == {x[2], x[3]}:
            add('M2', ('mark', x[1], x[:4] + (x[4][2][2],)))
    if k in ('or0', 'or1') and x[4][0] == 'mark' and x[4][1] == inputs(x)[0]:
        add('M2', ('mark', x[1], x[:4] + (x[4][2],)))
    if (k == 'and' and x[3][0] == 'mark' and x[3][1] == x[2]
            and x[5][0] == 'mark' and x[5][1] == x[4]):
        add('M2', ('mark', x[1], ('and', x[1], x[2], x[3][2], x[4], x[5][2])))
    if grow and k == 'mark':
        add('M2', ('mark', x[1], x))
    # M3: a mark on a weakening disappears
    if k == 'mark' and x[2][0] == 'W' and x[2][1] == x[1]:
        add('M3', x[2])
    if grow and k == 'W':
        add('M3', ('mark', x[1], x))
    # M4: killing a marked axiom
    if k == 'mark' and x[2][0] == 'ax' and x[1] in (x[2][1], x[2][2]):
        a = x[2]
        add('M4', ('W', a[1], a[3], ('W', a[2], neg(a[3]), ('star',))))
    if k == 'W' and x[3][0] == 'W' and x[3][3] == ('star',) and x[3][2] == neg(x[2]):
        for p, q, F in ((x[1], x[3][1], x[2]), (x[3][1], x[1], x[3][2])):
            for mk in (p, q):
                add('M4', ('mark', mk, ('ax', p, q, F)))
    # M5: Mix unit
    if k == 'mix':
        if x[1] == ('star',):
            add('M5', x[2])
        if x[2] == ('star',):
            add('M5', x[1])
    if grow and k != 'star':
        add('M5', ('mix', ('star',), x))
    return out


def neighbours(d, allowed, fresh, any_c=True, grow=True):
    for path, x in positions(d):
        for name, new in local_moves(x, allowed, fresh, any_c, grow):
            yield name, replace(d, path, new)


# --------------------------------------------------------------------------- D, E, Lemma Nm

def d_move(c_node, fresh):
    """D (G5_FULL.md §2) at C_x whose premise is R₂(R₃ ρ), R_c of ∨ type at the copies."""
    _, o, i2, i3, r = c_node
    R2, R3 = r, r[4]
    if R2[1] != i2:
        R2, R3 = R3, R2
    assert {R2[1], R3[1]} == {i2, i3} and R2[0] in ('or2', 'or0', 'or1') and R3[0] in ('or2', 'or0', 'or1')
    rho = r[4][4]
    F = conclusion(c_node)[o]

    def ins(R):
        return {'or2': {0: R[2], 1: R[3]}, 'or0': {0: R[2]}, 'or1': {1: R[3]}}[R[0]]

    I2, I3 = ins(R2), ins(R3)
    new_in, prem = {}, rho
    for dgt in (0, 1):
        if dgt in I2 and dgt in I3:
            n = fresh()
            prem = ('C', n, I2[dgt], I3[dgt], prem)
            new_in[dgt] = n
        elif dgt in I2 or dgt in I3:
            new_in[dgt] = I2.get(dgt, I3.get(dgt))
    if 0 in new_in and 1 in new_in:
        return ('or2', o, new_in[0], new_in[1], prem)
    if 0 in new_in:
        return ('or0', o, new_in[0], F[2], prem)
    return ('or1', o, F[1], new_in[1], prem)


def eta_step(a, fresh):
    """E (G5_FULL.md §2): one η-step on a compound axiom."""
    _, p, q, A = a
    p0, p1, q0, q1 = fresh(), fresh(), fresh(), fresh()
    if A[0] == 'and':
        return ('or2', q, q0, q1, ('and', p, p0, ('ax', p0, q0, A[1]), p1, ('ax', p1, q1, A[2])))
    return ('or2', p, p0, p1, ('and', q, q0, ('ax', p0, q0, A[1]), q1, ('ax', p1, q1, A[2])))


def find_creator(d, x, path=()):
    """Path of the node creating occurrence x inside d (or None)."""
    if output(d) == x or (d[0] == 'ax' and x in (d[1], d[2])):
        return path
    for i in CHILD[d[0]]:
        r = find_creator(d[i], x, path + (i,))
        if r is not None:
            return r
    return None


def normalise(d, fresh=None):
    """Lemma Nm (G5_FULL.md §4): E, then D/O2 on a topmost contraction of a disjunction.
    The creator of each copy is pulled down to the contraction: each step is a
    commutation of the 24 families (∨-type rule) or O1 (weakening). Returns (d, log)."""
    fresh = fresh or Fresh('nm')
    log = Counter()
    while True:
        hit = next(((p, x) for p, x in positions(d) if x[0] == 'ax' and x[3][0] != 'lit'), None)
        if hit is None:
            break
        d = replace(d, hit[0], eta_step(hit[1], fresh))
        log['E'] += 1
    while True:
        conc_cache = {}

        def is_disj_c(x):
            return x[0] == 'C' and conclusion(x)[x[1]][0] == 'or'

        top = None
        for p, x in positions(d):
            if is_disj_c(x) and not any(is_disj_c(y) for _, y in positions(x) if y is not x):
                top = (p, x)
                break
        if top is None:
            return d, log
        p, c_node = top
        prem = c_node[4]
        pulled = []
        for copy in (c_node[2], c_node[3]):
            cp = find_creator(prem, copy)
            node = at(prem, cp)
            assert node[0] in ('or2', 'or0', 'or1', 'W'), node[0]
            if cp:
                log['O1' if node[0] == 'W' else 'family'] += len(cp)
            prem = replace(prem, cp, node[-1])
            pulled.append(node)
        # re-insert the copy creators directly above the contraction (weakening first)
        pulled.sort(key=lambda n: n[0] != 'W')
        for node in reversed(pulled):
            prem = node[:-1] + (prem,)
        c_new = c_node[:4] + (prem,)
        if prem[0] == 'W':
            surv = c_node[3] if prem[1] == c_node[2] else c_node[2]
            new = rename(prem[3], {surv: c_node[1]})
            log['O2'] += 1
        else:
            new = d_move(c_new, fresh)
            log['D'] += 1
        d = replace(d, p, new)


# --------------------------------------------------------------------------- Lemma R

def lemma_r(d, S=frozenset(), log=None):
    """The strategy of G5_LOCAL.md §6 on †_S π. Returns (weakenings {id: F}, core),
    core = ('star',) when ε_S π = none. Asserts every dead/alive claim of the proof."""
    log = log if log is not None else Counter()
    S = frozenset(S)
    k = d[0]
    if k == 'ax':
        if d[1] in S or d[2] in S:
            log['M4'] += 1
            if d[1] in S and d[2] in S:
                log['M3'] += 1
            return {d[1]: d[3], d[2]: neg(d[3])}, ('star',)
        return {}, d
    if k == 'W':
        if d[1] in S:
            log['M3'] += 1
        ws, core = lemma_r(d[3], S - {d[1]}, log)
        return {**ws, d[1]: d[2]}, core
    if k in ('or2', 'or0', 'or1', 'C'):
        o, ins = d[1], inputs(d)
        if o in S:
            log['M2'] += 1
        S2 = (S - {o}) | (frozenset(ins) if o in S else frozenset())
        ws, core = lemma_r(d[-1], S2, log)
        deadin = [i for i in ins if i in ws]
        rest = {x: F for x, F in ws.items() if x not in ins}
        c = conclusion(d[-1])
        if k == 'C':
            if len(deadin) == 2:
                log['O2'] += 1
                return {**rest, o: c[d[2]]}, core
            if len(deadin) == 1:
                log['O2'] += 1
                surv = [i for i in ins if i not in deadin][0]
                return rest, rename(core, {surv: o})
            return rest, d[:4] + (core,)
        if k == 'or2':
            Af, Bf = c[d[2]], c[d[3]]
            if len(deadin) == 2:
                log['O3'] += 2
                return {**rest, o: ('or', Af, Bf)}, core
            if d[2] in deadin:
                log['O3'] += 1
                return rest, ('or1', o, Af, d[3], core)
            if d[3] in deadin:
                log['O3'] += 1
                return rest, ('or0', o, d[2], Bf, core)
            return rest, d[:4] + (core,)
        F = conclusion(d)[o]
        if deadin:
            log['O3'] += 1
            return {**rest, o: F}, core
        return rest, d[:4] + (core,)
    if k == 'mix':
        c1 = frozenset(conclusion(d[1]))
        w1, k1 = lemma_r(d[1], S & c1, log)
        w2, k2 = lemma_r(d[2], S - c1, log)
        if ('star',) in (k1, k2):
            log['M5'] += 1
        return {**w1, **w2}, mix_star(k1, k2)
    if k == 'and':
        _, o, i0, r1, i1, r2 = d
        c1 = frozenset(conclusion(r1)) - {i0}
        c2 = frozenset(conclusion(r2)) - {i1}
        S1, S2 = S & c1, S & c2

        def finish(w1, k1, w2, k2):
            assert i0 in w1 and i1 in w2, 'Lemma R: both conjuncts must be weakened here'
            log['O4'] += 1
            if ('star',) in (k1, k2):
                log['M5'] += 1
            ws = {x: F for x, F in w1.items() if x != i0}
            ws.update({x: F for x, F in w2.items() if x != i1})
            ws[o] = ('and', w1[i0], w2[i1])
            return ws, mix_star(k1, k2)

        if o in S:
            log['M2'] += 1
            return finish(*lemma_r(r1, S1 | {i0}, log), *lemma_r(r2, S2 | {i1}, log))
        p1 = eps(r1, S1)
        if p1 is None or i0 not in conclusion(p1):
            w1, k1 = lemma_r(r1, S1, log)
            log['M1'] += 1
            return finish(w1, k1, *lemma_r(r2, S2 | {i1}, log))
        p2 = eps(r2, S2)
        if p2 is None or i1 not in conclusion(p2):
            w2, k2 = lemma_r(r2, S2, log)
            log['M1'] += 1
            w1, k1 = lemma_r(r1, S1 | {i0}, log)
            return finish(w1, k1, w2, k2)
        w1, k1 = lemma_r(r1, S1, log)
        w2, k2 = lemma_r(r2, S2, log)
        assert i0 not in w1 and i1 not in w2, 'Lemma R: both conjuncts must survive here'
        return {**w1, **w2}, ('and', o, i0, k1, i1, k2)
    raise ValueError(k)


def mix_star(a, b):
    if a == ('star',):
        return b
    if b == ('star',):
        return a
    return ('mix', a, b)


def marks(d, S):
    for x in sorted(S, key=repr):
        d = ('mark', x, d)
    return d


# --------------------------------------------------------------------------- random derivations

ATOMS = 'abc'


def rand_formula(rng, depth=2, atoms=ATOMS, p_and=0.5):
    if depth == 0 or rng.random() < 0.4:
        return lit(rng.choice(atoms), rng.random() < 0.5)
    return ('and' if rng.random() < p_and else 'or',
            rand_formula(rng, depth - 1, atoms, p_and), rand_formula(rng, depth - 1, atoms, p_and))


def rand_axiom(rng, fresh, compound=False):
    A = rand_formula(rng, 1) if compound and rng.random() < 0.3 else lit(rng.choice(ATOMS), rng.random() < 0.5)
    return ('ax', fresh(), fresh(), A)


def rand_step(rng, d, fresh, *, any_c=False, compound=False, marks_ok=False):
    c = conclusion(d)
    occ = sorted(c, key=repr)
    r = rng.random()
    if r < 0.15:
        return ('W', fresh(), rand_formula(rng), d)
    if r < 0.35 and len(occ) >= 2:
        i0, i1 = rng.sample(occ, 2)
        return ('or2', fresh(), i0, i1, d)
    if r < 0.45 and occ:
        i = rng.choice(occ)
        if rng.random() < 0.5:
            return ('or0', fresh(), i, rand_formula(rng, 1), d)
        return ('or1', fresh(), rand_formula(rng, 1), i, d)
    if r < 0.55:
        pairs = [(a, b) for a in occ for b in occ
                 if repr(a) < repr(b) and c[a] == c[b] and contractible(c[a], any_c)]
        if pairs:
            a, b = rng.choice(pairs)
            return ('C', fresh(), a, b, d)
    if r < 0.75 and occ:
        e = rand_proof(rng, 2, fresh, any_c=any_c, compound=compound)
        i0, i1 = rng.choice(occ), rng.choice(sorted(conclusion(e), key=repr))
        if rng.random() < 0.5:
            return ('and', fresh(), i0, d, i1, e)
        return ('and', fresh(), i1, e, i0, d)
    if r < 0.85:
        e = rand_proof(rng, 2, fresh, any_c=any_c, compound=compound)
        return ('mix', d, e) if rng.random() < 0.5 else ('mix', e, d)
    if marks_ok and occ and rng.random() < 0.5:
        return ('mark', rng.choice(occ), d)
    return d


def rand_proof(rng, steps, fresh, *, any_c=False, compound=False, marks_ok=False):
    d = rand_axiom(rng, fresh, compound)
    for _ in range(steps):
        d = rand_step(rng, d, fresh, any_c=any_c, compound=compound, marks_ok=marks_ok)
    return d


def same_context(rng, l, r, steps, fresh, any_c=True):
    """Extend l and r by the same random context (including marks)."""
    for _ in range(steps):
        state, n0 = rng.getstate(), fresh.n
        l2 = rand_step(rng, l, fresh, any_c=any_c, marks_ok=True)
        rng.setstate(state)
        fresh.n = n0
        r2 = rand_step(rng, r, fresh, any_c=any_c, marks_ok=True)
        l, r = l2, r2
    return l, r


# --------------------------------------------------------------------------- move instances (L1, F1)

def instance(name, rng, fresh, any_c=True):
    """A random instance (l, r) of a move, or None if the draw does not fit."""
    rp = lambda n=3: rand_proof(rng, n, fresh, any_c=any_c)
    pick = lambda c: rng.choice(sorted(c, key=repr))
    if name == 'O1':
        rho = rp()
        R = rand_step(rng, rho, fresh, any_c=any_c)
        if R is rho or R[0] == 'mark':
            return None
        o, A = fresh(), rand_formula(rng)
        l = tuple(('W', o, A, x) if x is rho else x for x in R)
        return l, ('W', o, A, R)
    if name == 'O2':
        rho = rp()
        c = conclusion(rho)
        cands = [x for x in sorted(c, key=repr) if contractible(c[x], any_c)]
        if not cands:
            return None
        i3, i2, o = rng.choice(cands), fresh(), fresh()
        return ('C', o, i2, i3, ('W', i2, c[i3], rho)), rename(rho, {i3: o})
    if name == 'O3':
        rho = rp()
        i1, i0, o, A = pick(conclusion(rho)), fresh(), fresh(), rand_formula(rng)
        if rng.random() < 0.5:
            return ('or2', o, i0, i1, ('W', i0, A, rho)), ('or1', o, A, i1, rho)
        B = rand_formula(rng)
        return ('or0', o, i0, B, ('W', i0, A, rho)), ('W', o, ('or', A, B), rho)
    if name == 'O4':
        r1, r2 = rp(), rp()
        i0, i1, o = fresh(), fresh(), fresh()
        A, B = rand_formula(rng), rand_formula(rng)
        return (('and', o, i0, ('W', i0, A, r1), i1, ('W', i1, B, r2)),
                ('W', o, ('and', A, B), ('mix', r1, r2)))
    if name == 'O5':
        rho, i0, o, A = rp(), fresh(), fresh(), rand_formula(rng)
        a = rand_axiom(rng, fresh)
        return (('and', o, i0, ('W', i0, A, rho), a[1], a),
                ('W', o, ('and', A, a[3]), ('W', a[2], neg(a[3]), rho)))
    if name == 'M1':
        r1, r2, i0, o, A = rp(), rp(4), fresh(), fresh(), rand_formula(rng)
        i1 = pick(conclusion(r2))
        l = ('and', o, i0, ('W', i0, A, r1), i1, r2)
        return l, ('and', o, i0, ('W', i0, A, r1), i1, ('mark', i1, r2))
    if name == 'M2':
        rho = rp(4)
        R = rand_step(rng, rho, fresh, any_c=any_c)
        if R is rho:
            return None
        z = pick(conclusion(R))
        moves = [new for nm, new in local_moves(('mark', z, R), {'M2'}, fresh, any_c, grow=False)
                 if new[0] != 'mark' or new[1] != z]
        if not moves:
            return None
        return ('mark', z, R), rng.choice(moves)
    if name == 'M3':
        rho, o, A = rp(), fresh(), rand_formula(rng)
        return ('mark', o, ('W', o, A, rho)), ('W', o, A, rho)
    if name == 'M4':
        a = rand_axiom(rng, fresh, compound=True)
        return ('mark', rng.choice([a[1], a[2]]), a), ('W', a[1], a[3], ('W', a[2], neg(a[3]), ('star',)))
    if name == 'M5':
        rho = rp()
        return ('mix', ('star',), rho), rho
    if name == 'BAD':  # McKinley-style coarse excision (negative control)
        r1, r2, i0, o, A = rp(2), rp(4), fresh(), fresh(), rand_formula(rng)
        c2 = conclusion(r2)
        i1 = pick(c2)
        r = ('W', o, ('and', A, c2[i1]), r1)
        for x, F in sorted(c2.items(), key=repr):
            if x != i1:
                r = ('W', x, F, r)
        return ('and', o, i0, ('W', i0, A, r1), i1, r2), r
    if name.startswith('D'):
        return d_instance(name[1:] or rng.choice(['vv', '0v', '01', '00']), rng, fresh)
    if name == 'E':
        A = rand_formula(rng, 2)
        if A[0] == 'lit':
            return None
        p, q = fresh(), fresh()
        return ('ax', p, q, A), eta_step(('ax', p, q, A), fresh)
    raise ValueError(name)


def d_instance(shape, rng, fresh):
    A, B = rand_formula(rng, 1), rand_formula(rng, 1)
    o, i2, i3, a2, b2, a3, b3 = (fresh() for _ in range(7))
    rho = rand_proof(rng, 2, fresh, any_c=True)

    def supply(r, need):
        for x, F in need:
            r = ('W', x, F, r) if rng.random() < 0.4 else ('mix', r, eta(F, x, fresh()))
        return r

    if shape == 'vv':
        rho = supply(rho, [(a2, A), (b2, B), (a3, A), (b3, B)])
        l = ('C', o, i2, i3, ('or2', i2, a2, b2, ('or2', i3, a3, b3, rho)))
    elif shape == '0v':
        rho = supply(rho, [(a2, A), (a3, A), (b3, B)])
        l = ('C', o, i2, i3, ('or0', i2, a2, B, ('or2', i3, a3, b3, rho)))
    elif shape == '01':
        rho = supply(rho, [(a2, A), (b3, B)])
        l = ('C', o, i2, i3, ('or0', i2, a2, B, ('or1', i3, A, b3, rho)))
    else:
        rho = supply(rho, [(a2, A), (a3, A)])
        l = ('C', o, i2, i3, ('or0', i2, a2, B, ('or0', i3, a3, B, rho)))
    return l, d_move(l, fresh)


# --------------------------------------------------------------------------- families and invariants

def pi_n(n):
    """π_n of G5_LOCAL.md §5.2: e weakened, conjoined with a ∨/Mix tower over n axioms."""
    def rho(m):
        if m == n:
            return ('ax', f'Z{n}', f'q{n}', lit(f'b{n}'))
        return ('or2', f'Z{m}', f'b{m}', f'Z{m+1}',
                ('mix', ('ax', f'b{m}', f'q{m}', lit(f'b{m}')), rho(m + 1)))
    return ('and', 'y', 'e0', ('W', 'e0', lit('e'), ('ax', 'p', 'pb', lit('d'))), 'Z1', rho(1))


def z_formula(m, n):
    F = lit(f'b{n}')
    for j in range(n - 1, m - 1, -1):
        F = ('or', lit(f'b{j}'), F)
    return F


def pi_y(m, t):
    """π^Y of G5_OBSTRUCTION.md §3 with m atoms in Y and t disjunctions above it."""
    axs = {i: ('ax', f'y{i}', f'q{i}', lit(f'y{i}')) for i in range(1, m + 1)}

    def kappa(i):
        if i == m:
            return axs[m]
        nxt = f'Y{i+1}' if i + 1 < m else f'y{m}'
        return ('and', f'Y{i}', f'y{i}', axs[i], nxt, kappa(i + 1))

    body, top = kappa(1), 'Y1'
    for j in range(t, 0, -1):
        body = ('or1', f'X{j}', lit(f'c{j}'), top, body)
        top = f'X{j}'
    return ('and', 'y', 'e0', ('W', 'e0', lit('e'), ('ax', 'p', 'pb', lit('d'))), top, body)


def y_formula(m, first=1):
    F = lit(f'y{m}')
    for i in range(m - 1, first - 1, -1):
        F = ('and', lit(f'y{i}'), F)
    return F


def raw_transposition_pair(m, t):
    """The address-exchange counterexample of docs/classical/propositional/proofs/G5_OBSTRUCTION.md §11, for width m ≥ 2 and tower height t.

    The hole h proves Y@a by contracting u = ∧(y₁ from an axiom at i, κ₂) with
    v = ∧(a weakened y₁ at j, a weakened Y₂). The second hole h′ swaps i and j in the two
    leaves only, as a raw substitution of stored addresses does: the rules below still
    consume i and j, so the axiom now feeds v and the weakening feeds u. h′ is not a
    transport of h (G5_LOCAL.md §5.1). Returns (σ, σ′, h, h′), with σ′ = σ[h′/h].
    """
    def kappa(i):
        ax = ('ax', f'y{i}', f'q{i}', lit(f'y{i}'))
        if i == m:
            return ax, f'y{m}'
        rest, top = kappa(i + 1)
        return ('and', f'Y{i}', f'y{i}', ax, top, rest), f'Y{i}'

    k2, top2 = kappa(2)

    def hole(leaf):
        U = ('and', 'u', 'i', leaf, top2, k2)
        V = ('and', 'v', 'j', U, 'v1', ('W', 'v1', y_formula(m, 2), ('star',)))
        body, top = ('C', 'a', 'u', 'v', V), 'a'
        for j in range(t, 0, -1):
            body = ('or1', f'X{j}', lit(f'c{j}'), top, body)
            top = f'X{j}'
        return body, top

    h, top = hole(('W', 'j', lit('y1'), ('ax', 'i', 'q1', lit('y1'))))
    h2, _ = hole(('W', 'i', lit('y1'), ('ax', 'j', 'q1', lit('y1'))))
    k = ('W', 'e0', lit('e'), ('ax', 'p', 'pb', lit('d')))
    return ('and', 'y', 'e0', k, top, h), ('and', 'y', 'e0', k, top, h2), h, h2


def sequents(d):
    """Ilax at every node: a list of (conclusion, tokens, edges)."""
    out = []
    for _, x in positions(d):
        c, t, e, _ = ilax(x)
        out.append((c, t, e))
    return out


def psi(d, k, n):
    """Ψ_k of G5_LOCAL.md §5.3 for derivations of Σ_n."""
    Z = z_formula(k, n)
    best = 0
    for c, t, _ in sequents(d):
        for o, F in c.items():
            if F == Z:
                best = max(best, len({p for (oo, p) in t.values() if oo == o}))
    return best


def full_cliques(t, e, o, P, F):
    leaves = [P + lf for lf in leaf_paths(sub(F, P))]
    per = [[x for x, (oo, p) in t.items() if oo == o and p == lf] for lf in leaves]
    if any(not g for g in per):
        return

    def rec(i, chosen):
        if i == len(per):
            yield list(chosen)
            return
        for x in per[i]:
            if all(frozenset((x, y)) in e for y in chosen):
                chosen.append(x)
                yield from rec(i + 1, chosen)
                chosen.pop()

    yield from rec(0, [])


def clq(d, m):
    """Clq of G5_OBSTRUCTION.md §3: an occurrence of Y carrying a full clique."""
    Y = y_formula(m)
    for c, t, e in sequents(d):
        for o, F in c.items():
            if F == Y and next(full_cliques(t, e, o, (), F), None) is not None:
                return True
    return False


# --------------------------------------------------------------------------- local replacements

def _cuts(tau, s):
    """Top parts of tau with at most s rule instances; yields the list of hole subterms."""
    def rec(d, budget):
        yield [d], 0
        if budget == 0:
            return
        ch = children(d)
        if not ch:
            yield [], 1
            return

        def comb(i, rem):
            if i == len(ch):
                yield [], 0
                return
            for hs, used in rec(ch[i], rem):
                for hs2, used2 in comb(i + 1, rem - used):
                    yield hs + hs2, used + used2

        for hs, used in comb(0, budget - 1):
            yield hs, used + 1

    for hs, _ in rec(tau, s):
        yield hs


def _bijections(src, dst):
    if sorted(map(repr, src.values())) != sorted(map(repr, dst.values())):
        return
    groups = {}
    for i, F in src.items():
        groups.setdefault(repr(F), [[], []])[0].append(i)
    for i, F in dst.items():
        groups[repr(F)][1].append(i)
    keys = list(groups)

    def rec(j, m):
        if j == len(keys):
            yield dict(m)
            return
        a, b = groups[keys[j]]
        for perm in itertools.permutations(b):
            yield from rec(j + 1, {**m, **dict(zip(a, perm))})

    yield from rec(0, {})


def _gen(D, b, holes, hseqs, fresh):
    """Every derivation of sequent D with at most b rule instances over holes, axioms, ∗."""
    for j, hs in enumerate(hseqs):
        for m in _bijections(hs, D):
            h = holes[j]
            full = {x: fresh() for x in set(ids(h)) if x not in m}
            full.update(m)
            yield rename(h, full), Counter({j: 1})
    if not D:
        yield ('star',), Counter()
    if b == 0:
        return
    items = sorted(D.items(), key=repr)
    if len(D) == 2:
        (o1, F1), (o2, F2) = items
        if F2 == neg(F1):
            yield ('ax', o1, o2, F1), Counter()
    for o, F in items:
        R = {x: G for x, G in D.items() if x != o}
        for s_, u in _gen(R, b - 1, holes, hseqs, fresh):
            yield ('W', o, F, s_), u
        if F[0] == 'or':
            i0, i1 = fresh(), fresh()
            for s_, u in _gen({**R, i0: F[1], i1: F[2]}, b - 1, holes, hseqs, fresh):
                yield ('or2', o, i0, i1, s_), u
            for s_, u in _gen({**R, i0: F[1]}, b - 1, holes, hseqs, fresh):
                yield ('or0', o, i0, F[2], s_), u
            for s_, u in _gen({**R, i1: F[2]}, b - 1, holes, hseqs, fresh):
                yield ('or1', o, F[1], i1, s_), u
        i2, i3 = fresh(), fresh()
        for s_, u in _gen({**R, i2: F, i3: F}, b - 1, holes, hseqs, fresh):
            yield ('C', o, i2, i3, s_), u
        if F[0] == 'and':
            i0, i1 = fresh(), fresh()
            keys = sorted(R, key=repr)
            for mask in range(2 ** len(keys)):
                D1 = {kk: R[kk] for n, kk in enumerate(keys) if mask >> n & 1}
                D2 = {kk: R[kk] for n, kk in enumerate(keys) if not mask >> n & 1}
                for b1 in range(b):
                    for s1, u1 in _gen({**D1, i0: F[1]}, b1, holes, hseqs, fresh):
                        for s2, u2 in _gen({**D2, i1: F[2]}, b - 1 - b1, holes, hseqs, fresh):
                            yield ('and', o, i0, s1, i1, s2), u1 + u2
    keys = sorted(D, key=repr)
    for mask in range(1, 2 ** len(keys) - 1):
        if not mask & 1:
            continue
        D1 = {kk: D[kk] for n, kk in enumerate(keys) if mask >> n & 1}
        D2 = {kk: D[kk] for n, kk in enumerate(keys) if not mask >> n & 1}
        for b1 in range(b):
            for s1, u1 in _gen(D1, b1, holes, hseqs, fresh):
                for s2, u2 in _gen(D2, b - 1 - b1, holes, hseqs, fresh):
                    yield ('mix', s1, s2), u1 + u2


def local_replacements(sigma, s, invariant):
    """Strong form of Lemma N2 (G5_OBSTRUCTION.md §4, Remark): at every position, every
    top part l with ≤ s rules and every r with ≤ s rules over its holes (holes with more
    than s conclusion occurrences used once, others 0–2 times), with CP(l) ≅ CP(r), must
    preserve `invariant`. Returns (tried, cp_preserving, counterexample or None)."""
    fresh = Fresh('lr')
    tried = sound = 0
    for path, tau in positions(sigma):
        D = conclusion(tau)
        htau = hub(tau)
        seen = set()
        for holes in _cuts(tau, s):
            key = tuple(map(repr, holes))
            if key in seen:
                continue
            seen.add(key)
            hseqs = [conclusion(h) for h in holes]
            for r, use in _gen(D, s, holes, hseqs, fresh):
                if any((len(hs) > s and use.get(j, 0) != 1) or use.get(j, 0) > 2
                       for j, hs in enumerate(hseqs)):
                    continue
                tried += 1
                if not iso(htau, hub(r)):
                    continue
                sound += 1
                sigma2 = replace(sigma, path, r)
                if not invariant(sigma2):
                    return tried, sound, (tau, r)
    return tried, sound, None


# --------------------------------------------------------------------------- G4 bridge

def _to_int_formula(F, atoms):
    if F[0] == 'lit':
        n = atoms.setdefault(F[1], len(atoms) + 1)
        return n if F[2] else -n
    return ('&' if F[0] == 'and' else '|', _to_int_formula(F[1], atoms), _to_int_formula(F[2], atoms))


def to_lkstar(d, order=None, atoms=None):
    """Convert an ordinary LK* derivation (atomic axioms, contraction only on literals and
    conjunctions, no weakening, ∗ or marks) to (sequent, lkstar.Proof) with root slots in
    `order` (default: identifiers sorted by repr)."""
    if __package__:
        from . import lkstar as lk
    else:
        import lkstar as lk
    atoms = {} if atoms is None else atoms
    conc = conclusion(d, any_c=False)
    order = order or sorted(conc, key=repr)
    addr = {o: (i,) for i, o in enumerate(order)}

    def build(x):
        k = x[0]
        if k == 'ax':
            p, q, F = x[1], x[2], x[3]
            assert F[0] == 'lit'
            pos, negv = (p, q) if F[2] else (q, p)
            return lk.Proof('Ax', addr[pos], negative=addr[negv])
        if k == 'mix':
            return lk.Proof('Mix', (), (build(x[1]), build(x[2])))
        a = addr[x[1]]
        if k == 'and':
            addr[x[2]], addr[x[4]] = a + (0,), a + (1,)
            return lk.Proof('&', a, (build(x[3]), build(x[5])))
        if k == 'C':
            addr[x[2]], addr[x[3]] = a + (2,), a + (3,)
            return lk.Proof('C', a, (build(x[4]),))
        if k == 'or2':
            addr[x[2]], addr[x[3]] = a + (0,), a + (1,)
            return lk.Proof('V', a, (build(x[4]),))
        if k == 'or0':
            addr[x[2]] = a + (0,)
            return lk.Proof('V0', a, (build(x[4]),))
        if k == 'or1':
            addr[x[3]] = a + (1,)
            return lk.Proof('V1', a, (build(x[4]),))
        raise ValueError(f'not an LK* rule: {k}')

    proof = build(d)
    seq = tuple(_to_int_formula(conc[o], atoms) for o in order)
    return seq, proof


def from_lkstar(sequent, proof, names=None):
    """Convert an lkstar.Proof of `sequent` into this module's representation; identifiers
    are lkstar addresses."""
    def formula(a):
        f = sequent[a[0]]
        for dgt in a[1:]:
            if dgt < 2:
                f = f[1 + dgt]
        return f

    def conv(f):
        if isinstance(f, int):
            return lit((names or {}).get(abs(f), f'a{abs(f)}'), f > 0)
        return ('and' if f[0] == '&' else 'or', conv(f[1]), conv(f[2]))

    def build(t):
        r, a = t.rule, t.at
        if r == 'Ax':
            return ('ax', a, t.negative, conv(formula(a)))
        kids = [build(c) for c in t.children]
        if r == 'Mix':
            return ('mix', kids[0], kids[1])
        if r == '&':
            return ('and', a, a + (0,), kids[0], a + (1,), kids[1])
        if r == 'C':
            return ('C', a, a + (2,), a + (3,), kids[0])
        if r == 'V':
            return ('or2', a, a + (0,), a + (1,), kids[0])
        f = conv(formula(a))
        if r == 'V0':
            return ('or0', a, a + (0,), f[2], kids[0])
        return ('or1', a, f[1], a + (1,), kids[0])

    return build(proof)


def count_rule(d, rule):
    return sum(1 for _, x in positions(d) if x[0] == rule)


_G4_CACHE = {}


def g4_classes(seq, bound):
    """lkstar's exhaustive G4 search for one sequent: (index of each proof, component ids)."""
    if __package__:
        from . import lkstar as lk
    else:
        import lkstar as lk
    key = (seq, bound)
    if key not in _G4_CACHE:
        ps = lk.proofs(seq, bound)
        _G4_CACHE[key] = ({p: i for i, p in enumerate(ps)},
                          lk.components(len(ps), lk.move_graph(ps)))
    return _G4_CACHE[key]


def core_small(core, leaves=7, contractions=1):
    """Whether lkstar's exhaustive search on the core's sequent is cheap."""
    c = conclusion(core, any_c=False)
    return (sum(len(leaf_paths(F)) for F in c.values()) <= leaves
            and count_rule(core, 'C') <= contractions)


def g4_related(core1, core2):
    """Whether two LK* cores of the same sequent are related by the 24 families, by
    lkstar's exhaustive search: same connected component of its move graph."""
    c1, c2 = conclusion(core1, any_c=False), conclusion(core2, any_c=False)
    if c1 != c2:
        return False
    order = sorted(c1, key=repr)
    atoms = {}
    s1, p1 = to_lkstar(core1, order, atoms)
    s2, p2 = to_lkstar(core2, order, atoms)
    assert s1 == s2
    bound = max(count_rule(core1, 'C'), count_rule(core2, 'C'))
    index, comp = g4_classes(s1, bound)
    if p1 not in index or p2 not in index:
        raise AssertionError('core missing from the lkstar enumeration')
    return comp[index[p1]] == comp[index[p2]]


def core_of(d):
    """Normalise (Lemma Nm), then take ε: the LK* core of gc(normalise(d))."""
    n, _ = normalise(d)
    return eps(n)


# --------------------------------------------------------------------------- bounded search (L2, L4)

def search(start, target, allowed, cap, limit, any_c=False):
    """Breadth-first search over marked derivations from `start` with the moves `allowed`
    (both directions), never exceeding `cap` nodes. Returns (found, states, exhausted)."""
    keep = frozenset(conclusion(start))
    fresh = Fresh('bfs')
    tkey = target_key(target, keep)
    seen = {canon(start, keep)}
    queue = deque([start])
    while queue:
        d = queue.popleft()
        if target_key(d, keep) == tkey:
            return True, len(seen), False
        for _, d2 in neighbours(d, allowed, fresh, any_c=any_c, grow=True):
            if nodes(d2) > cap or not well_formed(d2, any_c):
                continue
            key = canon(d2, keep)
            if key not in seen:
                if len(seen) >= limit:
                    return False, len(seen), False
                seen.add(key)
                queue.append(d2)
    return False, len(seen), True


ABLATION_SAMPLES = {
    # name: (derivation, short description)
    'W past or': (('or2', 'z', 'a', 'b', ('W', 'x', lit('e'), ('ax', 'a', 'b', lit('d')))),
                 'a weakening above an unrelated disjunction'),
    'weakened copy': (('C', 'o', 'c2', 'c3', ('W', 'c2', lit('d'), ('ax', 'c3', 'q', lit('d')))),
                      'contraction with a weakened copy'),
    'weakened disjunct': (('or2', 'z', 'a', 'b', ('W', 'a', lit('e'), ('ax', 'b', 'q', lit('d')))),
                          'a disjunction with a weakened input'),
    'weakened conjunction': (('and', 'x', 'a', ('W', 'a', lit('e'), ('ax', 'p', 'q', lit('d'))),
                              'b', ('W', 'b', lit('f'), ('ax', 'r', 's', lit('c')))),
                             'a conjunction of two weakened conjuncts'),
    'dead axiom': (('and', 'x', 'a', ('W', 'a', lit('e'), ('ax', 'p', 'q', lit('d'))),
                    'b', ('ax', 'b', 'r', lit('c'))),
                   'an axiom on the partner of a weakened conjunct'),
    'dead disjunction': (('and', 'x', 'a', ('W', 'a', lit('e'), ('ax', 'p', 'q', lit('d'))),
                          'b', ('or2', 'b', 'u', 'v', ('ax', 'u', 'v', lit('c')))),
                         'a dead disjunction over an axiom'),
}


def ablation(cap_extra=4, limit=60000, moves=THEOREM_L, samples=None):
    """L4: for each sample and each move X of `moves`, is gc reached by a bounded search
    without X? Returns {sample: {'full': bool, X: 'reached' | 'not reached' | 'limit'}}."""
    samples = samples or ABLATION_SAMPLES
    out = {}
    for name, (d, _) in samples.items():
        target = gc(d)
        cap = nodes(d) + cap_extra
        row = {}
        found, n, _ = search(d, target, set(moves), cap, limit)
        row['full'] = (found, n)
        for x in moves:
            f, n, exhausted = search(d, target, set(moves) - {x}, cap, limit)
            row[x] = ('reached' if f else 'not reached' if exhausted else 'limit', n)
        out[name] = row
    return out


def schematic_m3():
    """Is M3 derivable from the other moves of Theorem L? Search from †_o(W[A]_o h) to
    W[A]_o h with h an opaque hole (a found path is valid for every filling of h)."""
    h = ('hole', 'h', ((('g', 0), lit('c')), (('g', 1), lit('c', False))))
    l = ('mark', 'o', ('W', 'o', lit('e'), h))
    r = ('W', 'o', lit('e'), h)
    return l, r


# --------------------------------------------------------------------------- Lemma R′ (no M3)

def lemma_r_no_m3(d, S=frozenset(), log=None):
    """A variant of Lemma R that never uses M3 (G5_LOCAL.md §6, Remark on M3).

    Invariant: †_S π reduces, without M3, to W_{Γ⁻_S}(ε_S π) in which some weakenings W_y
    with y ∈ S still carry their mark †_y. Marks left on dead weakenings are later removed
    by M2(b) backwards and O2/O3/O4 (when all inputs are marked), or by M1 backwards (when
    the marked occurrence is a conjunct whose partner is weakened). Returns
    (weakenings {id: F}, marked ids T ⊆ S, core)."""
    log = log if log is not None else Counter()
    S = frozenset(S)
    k = d[0]
    if k == 'ax':
        p, q = d[1], d[2]
        if p in S or q in S:
            log['M4'] += 1
            if p in S and q in S:
                log['M2'] += 1          # commute the marks, kill with the inner one
                return {p: d[3], q: neg(d[3])}, {p}, ('star',)
            return {p: d[3], q: neg(d[3])}, set(), ('star',)
        return {}, set(), d
    if k == 'W':
        ws, T, core = lemma_r_no_m3(d[3], S - {d[1]}, log)
        T = set(T) | ({d[1]} if d[1] in S else set())
        return {**ws, d[1]: d[2]}, T, core
    if k in ('or2', 'or0', 'or1', 'C'):
        o, ins = d[1], inputs(d)
        S2 = (S - {o}) | (frozenset(ins) if o in S else frozenset())
        if o in S:
            log['M2'] += 1
        ws, T, core = lemma_r_no_m3(d[-1], S2, log)
        deadin = [i for i in ins if i in ws]
        marked_in = [i for i in ins if i in T]
        assert set(marked_in) <= set(deadin) and (not marked_in or o in S)
        rest = {x: F for x, F in ws.items() if x not in ins}
        Trest = set(T) - set(ins)
        mark_o = {o} if marked_in else set()
        if marked_in:
            log['M2'] += 1              # marks moved down below the rule (M2(b) reversed)
        c = conclusion(d[-1])
        if k == 'C':
            if len(deadin) == 2:
                log['O2'] += 1
                return {**rest, o: c[d[2]]}, Trest | mark_o, core
            assert not marked_in
            if len(deadin) == 1:
                log['O2'] += 1
                surv = [i for i in ins if i not in deadin][0]
                return rest, Trest, rename(core, {surv: o})
            return rest, Trest, d[:4] + (core,)
        F = conclusion(d)[o]
        if len(deadin) == len(ins):
            log['O3'] += len(ins)
            return {**rest, o: F}, Trest | mark_o, core
        assert not marked_in
        if k == 'or2' and deadin:
            log['O3'] += 1
            if d[2] in deadin:
                return rest, Trest, ('or1', o, c[d[2]], d[3], core)
            return rest, Trest, ('or0', o, d[2], c[d[3]], core)
        return rest, Trest, d[:4] + (core,)
    if k == 'mix':
        c1 = frozenset(conclusion(d[1]))
        w1, T1, k1 = lemma_r_no_m3(d[1], S & c1, log)
        w2, T2, k2 = lemma_r_no_m3(d[2], S - c1, log)
        if ('star',) in (k1, k2):
            log['M5'] += 1
        return {**w1, **w2}, set(T1) | set(T2), mix_star(k1, k2)
    if k == 'and':
        _, o, i0, r1, i1, r2 = d
        c1 = frozenset(conclusion(r1)) - {i0}
        c2 = frozenset(conclusion(r2)) - {i1}
        S1, S2 = S & c1, S & c2

        def finish(w1, T1, k1, w2, T2, k2, both_forced):
            assert i0 in w1 and i1 in w2
            m0, m1 = i0 in T1, i1 in T2
            new_mark = set()
            if m0 and m1:
                assert both_forced
                log['M2'] += 1          # both conjunct marks move below the ∧
                new_mark = {o}
            elif m0 or m1:
                log['M1'] += 1          # M1 backwards: the partner is weakened
            log['O4'] += 1
            if ('star',) in (k1, k2):
                log['M5'] += 1
            ws = {x: F for x, F in w1.items() if x != i0}
            ws.update({x: F for x, F in w2.items() if x != i1})
            ws[o] = ('and', w1[i0], w2[i1])
            T = (set(T1) - {i0}) | (set(T2) - {i1}) | new_mark
            return ws, T, mix_star(k1, k2)

        if o in S:
            log['M2'] += 1
            return finish(*lemma_r_no_m3(r1, S1 | {i0}, log), *lemma_r_no_m3(r2, S2 | {i1}, log), True)
        p1 = eps(r1, S1)
        if p1 is None or i0 not in conclusion(p1):
            w1, T1, k1 = lemma_r_no_m3(r1, S1, log)
            log['M1'] += 1
            return finish(w1, T1, k1, *lemma_r_no_m3(r2, S2 | {i1}, log), False)
        p2 = eps(r2, S2)
        if p2 is None or i1 not in conclusion(p2):
            w2, T2, k2 = lemma_r_no_m3(r2, S2, log)
            log['M1'] += 1
            w1, T1, k1 = lemma_r_no_m3(r1, S1 | {i0}, log)
            return finish(w1, T1, k1, w2, T2, k2, False)
        w1, T1, k1 = lemma_r_no_m3(r1, S1, log)
        w2, T2, k2 = lemma_r_no_m3(r2, S2, log)
        return {**w1, **w2}, set(T1) | set(T2), ('and', o, i0, k1, i1, k2)
    raise ValueError(k)


# --------------------------------------------------------------------------- smallest ablation witnesses

def small_derivations(max_nodes, atoms=('c', 'd'), extra=('e',)):
    """All ordinary LK*W derivations with at most max_nodes nodes, built from atomic axioms
    on `atoms` (positive at the first identifier); weakenings of the literals of `atoms`
    (both signs) and of `extra`; ∨₀/∨₁ with default `extra`; ∨, contraction, ∧ and Mix.
    Up to renaming of identifiers. Yields (nodes, derivation) in increasing size."""
    wlits = [lit(a, s) for a in atoms for s in (True, False)] + [lit(e) for e in extra]
    fresh = Fresh('sd')
    seen = set()
    by_size = {}

    def keep(d, bucket):
        key = repr(canon(d, frozenset()))
        if key not in seen:
            seen.add(key)
            bucket.append(d)

    by_size[1] = []
    for a in atoms:
        keep(('ax', fresh(), fresh(), lit(a)), by_size[1])
    for n in range(2, max_nodes + 1):
        out = []
        for d in by_size[n - 1]:
            c = conclusion(d)
            occ = sorted(c, key=repr)
            for F in wlits:
                keep(('W', fresh(), F, d), out)
            for i0 in occ:
                for i1 in occ:
                    if i0 != i1:
                        keep(('or2', fresh(), i0, i1, d), out)
                for e in extra:
                    keep(('or0', fresh(), i0, lit(e), d), out)
                    keep(('or1', fresh(), lit(e), i0, d), out)
            for i, i2 in enumerate(occ):
                for i3 in occ[i + 1:]:
                    if c[i2] == c[i3] and contractible(c[i2], False):
                        keep(('C', fresh(), i2, i3, d), out)
        for a in range(1, n - 1):
            b = n - 1 - a
            for d1 in by_size[a]:
                for d2 in by_size[b]:
                    d2 = rename(d2, {x: fresh() for x in set(ids(d2))})
                    for i0 in sorted(conclusion(d1), key=repr):
                        for i1 in sorted(conclusion(d2), key=repr):
                            keep(('and', fresh(), i0, d1, i1, d2), out)
                    if a <= b:
                        keep(('mix', d1, d2), out)
        by_size[n] = out
    for n in range(1, max_nodes + 1):
        for d in by_size[n]:
            yield n, d


def smallest_witnesses(max_nodes, cap_extra=4, limit=20000, moves=THEOREM_L):
    """For each move X, the smallest enumerated derivation π (small_derivations) such that
    the search with all moves reaches gc(π) but the search without X exhausts its bounded
    space without reaching it. Returns {X: (nodes, π) or None}, plus counts."""
    found = {x: None for x in moves}
    stats = Counter()
    for n, d in small_derivations(max_nodes):
        stats['enumerated'] += 1
        pending = [x for x in moves if found[x] is None]
        if not pending:
            break
        target = gc(d)
        keep = frozenset(conclusion(d))
        if target_key(d, keep) == target_key(target, keep):
            continue
        stats['nontrivial'] += 1
        cap = nodes(d) + cap_extra
        ok, _, _ = search(d, target, set(moves), cap, limit)
        if not ok:
            stats['full search inconclusive'] += 1
            continue
        for x in pending:
            f, _, exhausted = search(d, target, set(moves) - {x}, cap, limit)
            if not f and exhausted:
                found[x] = (n, d)
    return found, stats

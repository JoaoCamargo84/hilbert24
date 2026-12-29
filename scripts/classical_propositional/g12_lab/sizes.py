"""Exact sizes of the early and the late result of every run of a small input.

A state is a quotient (bis.py) whose classes carry multiplicities, so the sizes are exact integers.
table(s) maps a run (tuple of moves) to (early size, late size)."""
import sys, random
import fast as F
from fast import St, alive, keep, side, lit
import bis


def quotient(s, e, c):
    """Merge bisimilar links and add their multiplicities."""
    n = s.n
    col = [(tuple(sorted((s.loc[2*i], s.loc[2*i+1]))), e[i]) for i in range(n)]
    ids = {}; col = [ids.setdefault(x, len(ids)) for x in col]; k = len(ids)
    nb = []
    for t in range(2*n):
        a = s.adj[t]; l = []
        while a:
            b = a & -a; l.append(b.bit_length()-1); a ^= b
        nb.append(l)
    while True:
        ti = {}; tokc = [ti.setdefault((s.loc[t], col[t//2]), len(ti)) for t in range(2*n)]
        sig = []
        for i in range(n):
            a = (s.loc[2*i], frozenset(tokc[u] for u in nb[2*i]))
            b = (s.loc[2*i+1], frozenset(tokc[u] for u in nb[2*i+1]))
            sig.append((col[i],) + ((a, b) if a[0] <= b[0] else (b, a)))
        ids = {}; new = [ids.setdefault(x, len(ids)) for x in sig]
        if len(ids) == k: break
        col = new; k = len(ids)
    rep = {}; cnt = {}
    for i in range(n):
        rep.setdefault(col[i], i); cnt[col[i]] = cnt.get(col[i], 0) + c[i]
    reps = sorted(rep.values())
    tokpos = {}
    for j, i in enumerate(reps):
        for d in (0, 1): tokpos[(col[i], s.loc[2*i+d])] = 2*j+d
    loc = [None]*(2*len(reps)); adj = [0]*(2*len(reps))
    for j, i in enumerate(reps):
        for d in (0, 1):
            t = 2*i+d; loc[2*j+d] = s.loc[t]; r = 0
            for u in nb[t]: r |= 1 << tokpos[(col[u//2], s.loc[u])]
            adj[2*j+d] = r
    for a in range(len(adj)):
        x = adj[a]
        while x:
            b = x & -x; adj[b.bit_length()-1] |= 1 << a; x ^= b
    return St(s.seq, s.cuts, loc, adj), [e[i] for i in reps], [cnt[col[i]] for i in reps]


def lstep(s, e, c, m):
    z, q = m
    if q is None:
        fa = s.seq[z][1]; par = int(fa[0] == '&')
        whole = side(s, z, par); conj = side(s, z, 1-par); src = list(whole)
        for i in (0, 1):
            src += [l for l in conj if all(not (s.loc[t][0] == z and s.loc[t][1][1] == 1-i) for t in (2*l, 2*l+1))]
        r = F.compound(s, z); assert r.n == len(src)
        return r, [e[l] for l in src], [c[l] for l in src]
    f1 = side(s, z, q); f2 = side(s, z, 1-q)
    host = [i for i in f1 if s.loc[2*i][0] == z or s.loc[2*i+1][0] == z]; hs = set(host)
    fl = [e[i] for i in f1 if i not in hs] + [e[i] and e[g] for i in host for g in f2]
    cn = [c[i] for i in f1 if i not in hs] + [c[i]*c[g] for i in host for g in f2]
    r = F.literal(s, z, q); assert r.n == len(fl)
    return r, fl, cn


def advance(s, e, c, m):
    s, e, c = lstep(s, e, c, m)
    return quotient(s, bis.early(s, e), c)


class TooBig(Exception):
    pass


def table(s, cap=4000, moves=F.moves, budget=10**9):
    """{run: (early, late)} for all runs whose moves are allowed"""
    out = {}
    work = [0]
    def go(s, e, c, ms):
        if not s.cuts:
            a = alive(s)
            out[ms] = (sum(c[i] for i in range(s.n) if e[i]), sum(c[i] for i in a))
            return
        for m in moves(s):
            k = F.size(s, m)
            work[0] += k
            if k > cap or work[0] > budget: raise TooBig
            go(*advance(s, e, c, m), ms + (m,))
    e = bis.early(s, [True]*s.n)
    go(*quotient(s, e, [1]*s.n), ())
    return out

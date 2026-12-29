"""Test context lifting in a single leaf fibre as a timing criterion."""
import random
from collections import Counter
from itertools import combinations_with_replacement, product

import _paths
import fast as F
import check_g8h as C
import check_g8b as B
import hughes_cut as H
from atomic_cut import Proof
from compound_cut import dual


def meet(f,p,q):
    for i,j in zip(p,q):
        if i!=j: return f[0]
        f=f[1+i]
    return None


def parts(g,z):
    f=g.seq[z]
    cut=set(g.fibre(z))
    paths={u:g.site[u][1:] for u in cut}
    live={u for u in cut if g.mate[u] not in cut}
    returns={u for u in cut if g.mate[u] in cut}
    separated=all(meet(f,paths[u],paths[g.mate[u]])=='&' for u in returns)
    supported=set()
    for p in set(paths.values()):
        rest=[u for u in cut if paths[u]!=p]
        ids=set(g.site)-set(rest)-{g.mate[u] for u in rest}
        seq=list(g.seq)
        seq[z]=1
        d=Proof(tuple(seq),{u:((z,) if u in cut else g.site[u]) for u in ids},
                {u:g.mate[u] for u in ids},frozenset(e for e in g.edges if e<=ids))
        t=F.frm(H.State(d,()))
        kept=F.alive(t)
        order=[]
        for u in d.site:
            if g.mate[u] not in order: order.append(u)
        for i in kept: supported.update([order[i],g.mate[order[i]]])
    return (separated,live<=supported,{paths[u] for u in live},{paths[u] for u in live&supported})


def criterion(x,y):
    a,b,U,V=parts(x,0)
    c,d,W,T=parts(y,0)
    return a and c,b and d,U==W,V==T,bool(V and T)


def compare(x,y,bound=175):
    s=F.frm(H.encode(x,0,y,0))
    def descend(s,e):
        if not s.cuts: return [(len(F.alive(s)),e.n)]
        allpairs=[]
        for m in F.moves(s):
            if F.size(s,m)>bound: return
            r=descend(F.step(s,m),F.hub(F.step(e,m)))
            if r is None: return
            allpairs+=r
        return allpairs
    runs=descend(s,s)
    if runs is None: return
    if all(m==n for m,n in runs): return True
    if max(m for m,n in runs)>max(n for m,n in runs): return False
    return 'some loose'


def cases(rng,N=200):
    for f in (('|',1,2),('|',1,-1),('|',1,1),('|',('&',1,2),-1),('&',('|',1,-1),1)):
        atoms=(1,-1,2,-2)
        rows={r:[g for n in range(3) for rest in combinations_with_replacement(atoms,n)
                 for k in ((1,2,3) if n==2 else (1,2))
                 for g in C.annals([r,*rest],k) if g.fibre(0)] for r in (f,dual(f))}
        for r in rows: rows[r].append(B.fan(r))
        for x,y in rng.sample(a:=list(product(rows[f],rows[dual(f)])),min(len(a),N)): yield x,y


def main():
    rng=random.Random(12560)
    st=Counter()
    ex=list(B.controls())[3]
    delay=B.paired([('|',1,-1)],[(0,0),(0,1)]),B.fan(('&',-1,1))
    for name,(x,y) in [('C',ex[:2]),('delay',delay)]: print(name,criterion(x,y),compare(x,y),flush=True)
    for x,y in cases(rng):
        a=criterion(x,y)
        r=compare(x,y)
        st[r,a]+=1
        if r!=None and r!=all(a) and st[r,a]<=2: print('miss',r,a,x,y,flush=True)
    print(st)


if __name__=='__main__': main()

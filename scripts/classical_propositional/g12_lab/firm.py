"""Test: every component of an early result is firm; some late result has a component that is not."""
import sys,random,time
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, check_g8h as c, check_g8k as k, hughes_cut as h
from compound_cut import hub, restrict
def comps(z):
    links={}
    for u in z.site: links.setdefault(min(u,z.mate[u],key=repr),set()).update({u,z.mate[u]})
    nb={u:set() for u in z.site}
    for e in z.edges:
        a,b=tuple(e); nb[a].add(b); nb[b].add(a)
    left=set(z.site); out=[]
    while left:
        st=[left.pop()]; comp=set(st)
        while st:
            u=st.pop()
            for v in nb[u]|{z.mate[u]}:
                if v not in comp: comp.add(v); left.discard(v); st.append(v)
        out.append(comp)
    return out
def firm(z):
    """every component has no proper nonempty lifting subset"""
    for K in comps(z):
        for u in K:
            if u!=min(u,z.mate[u],key=repr): continue
            rest=K-{u,z.mate[u]}
            if rest and hub(restrict(z,rest)).site: return False
    return True
def job(a):
    part,n=a; rng=random.Random(99+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    for cut in g.cuts(rng,roots,n,lambda *cut: True):
        s=h.encode(*cut); early=h.results(s,early=True,limit=48)
        if early is None: st['early beyond']+=1; continue
        kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        fe=[firm(z) for z in early]
        st[kind,'early results',all(fe)]+=1
        if not all(fe): ex.append(('early not firm',cut))
        late=h.results(s,limit=32)
        if late is None: st['late beyond']+=1; continue
        fl=[firm(z) for z in late]
        st[kind,'some late result not firm',not all(fl)]+=1
        if all(fl): ex.append(('all late firm',cut))
    return st,ex[:3]
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for e in E[:4]: print(e[0]); x,i,y,j=e[1]; print('  ',x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges))); print('  ',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)))

import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, check_g8h as c, check_g8k as k, hughes_cut as h
def twins(z):
    """two links with the same sites and the same neighbour sets (up to swapping the twins)"""
    nb={u:set() for u in z.site}
    for e in z.edges:
        a,b=tuple(e); nb[a].add(b); nb[b].add(a)
    ls=[]
    for u in z.site:
        v=z.mate[u]
        if repr(u)<repr(v): ls.append((u,v))
    for i,(u,v) in enumerate(ls):
        for (u2,v2) in ls[:i]:
            for (p,q) in ((u2,v2),(v2,u2)):
                if z.site[u]==z.site[p] and z.site[v]==z.site[q]:
                    sw={u:p,p:u,v:q,q:v}
                    f=lambda S:{sw.get(x,x) for x in S}
                    if f(nb[u])==nb[p] and f(nb[v])==nb[q]: return True
    return False
def job(a):
    part,n=a; rng=random.Random(700+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    cs=g.cuts(rng,roots,n,lambda *cut: True)+(k.small_cuts()[part::8])
    for cut in cs:
        s=h.encode(*cut); early=h.results(s,early=True,limit=48)
        if early is None: st['beyond']+=1; continue
        kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        te=any(map(twins,early)); st[kind,'early has twins',te]+=1
        if te: ex.append(('early twins',cut))
        late=h.results(s,limit=32)
        if late is None: st['late beyond']+=1; continue
        tl=any(map(twins,late)); st[kind,'some late has twins',tl]+=1
        if not tl: ex.append(('no late twins',cut))
    return st,ex[:2]
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for w,cut in E[:4]: x,i,y,j=cut; print(w,x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges)),'|',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)))

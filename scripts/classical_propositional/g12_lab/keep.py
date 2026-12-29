"""Is 'free hub strictly larger than the early part' preserved by every step, on all inputs?"""
import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
def strict(s,e):
    E={i for i in range(s.n) if e[i]}; K=set(F.alive(s,cutsfree=tuple(s.cuts)))
    assert E<=K
    return K>E
def job(a):
    part,n=a; rng=random.Random(51+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        s0=F.frm(h.encode(*cut)); kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        for _ in range(6):
            s=s0; e=bis.early(s,[True]*s.n); prev=strict(s,e)
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>3000: break
                s2,e2=bis.lstep(s,e,m); e2=bis.early(s2,e2); s2,e2=bis.quotient(s2,e2)
                now=strict(s2,e2)
                st[kind,'C' if m[1] is None else 'L',prev,'->',now]+=1
                if prev and not now and len(ex)<2: ex.append((cut,m))
                s,e,prev=s2,e2,now
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)

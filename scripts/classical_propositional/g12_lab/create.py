import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
from keep import strict
from keep2 import at
def job(a):
    part,n=a; rng=random.Random(81+part); roots=g.pool(rng,1500,.3); st=Counter(); ex=[]
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        s0=F.frm(h.encode(*cut)); kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        for _ in range(8):
            s=s0; e=bis.early(s,[True]*s.n); ok=True
            while s.cuts:
                ms=F.moves(s); comp=[m for m in ms if m[1] is None]
                lits=[m for m in ms if m[1] is not None]
                both=[m for m in lits if at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1)]
                if both and rng.random()<.5: m=rng.choice(both); break
                if comp: m=rng.choice(comp)
                elif both: m=rng.choice(both); break
                else: ok=False; break
                if F.size(s,m)>3000: ok=False; break
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
            if not ok: st['no first both step']+=1; continue
            if F.size(s,m)>3000: st['big']+=1; continue
            pre=strict(s,e); t,f=bis.lstep(s,e,m); f=bis.early(t,f); t,f=bis.quotient(t,f)
            ncomp=sum(1 for z in t.cuts if not F.lit(t.seq[z][1])); 
            st[kind,'strict before' if pre else 'not strict before','strict after' if (strict(t,f) if t.cuts else set(F.alive(t))>{i for i in range(t.n) if f[i]}) else 'NOT strict after', 'last step' if not t.cuts else 'more']+=1
            if not pre and len(ex)<3 and not (strict(t,f) if t.cuts else True): ex.append((cut,m))
    return st,ex
if __name__=='__main__':
    T=Counter(); E=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s; E+=e
    for q,v in sorted(T.items(),key=repr): print(v,q)
    for (x,i,y,j),m in E[:3]: print(m,x.seq,i,sorted(x.site.items()),sorted(map(sorted,x.edges)),'|',y.seq,j,sorted(y.site.items()),sorted(map(sorted,y.edges)))

import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
from keep import strict
def at(s,ls,z,q): return any(s.loc[t][0]==z and s.loc[t][1][:1]==(q,) for i in ls for t in (2*i,2*i+1))
def job(a):
    part,n=a; rng=random.Random(61+part); roots=g.pool(rng,1500,.3); st=Counter()
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        s0=F.frm(h.encode(*cut)); kind='two-sided' if g.two_sided(*cut) else 'one-sided'
        for _ in range(6):
            s=s0; e=bis.early(s,[True]*s.n); prev=strict(s,e)
            while s.cuts:
                m=rng.choice(F.moves(s))
                if F.size(s,m)>3000: break
                if m[1] is not None:
                    z=m[0]; T=range(s.n); E=[i for i in range(s.n) if e[i]]
                    tT=(at(s,T,z,0),at(s,T,z,1)); tE=(at(s,E,z,0),at(s,E,z,1))
                s2,e2=bis.lstep(s,e,m); e2=bis.early(s2,e2); s2,e2=bis.quotient(s2,e2)
                now=strict(s2,e2)
                if m[1] is not None:
                    lab=lambda t:'both' if all(t) else 'none' if not any(t) else 'host side only' if t[m[1]] else 'guest side only'
                    st['T '+lab(tT),'E '+lab(tE),prev,'->',now]+=1
                s,e,prev=s2,e2,now
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)

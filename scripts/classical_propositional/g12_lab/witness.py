"""Witnesses of strictness after the first literal step (only compound steps before)."""
import sys,random
import _paths
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import check_g12 as g, hughes_cut as h
import fast as F, bis
from keep2 import at
def side_of(s,t):
    r,p=s.loc[t]
    if r in s.cuts: return 'XY'[p[0]]
    return None
def kinds(s,z,q):
    """for each new link of literal(s,z,q): (base/world, fused?, old link)"""
    f1=F.side(s,z,q); f2=F.side(s,z,1-q); host={}
    for i in f1:
        for t in (2*i,2*i+1):
            if s.loc[t][0]==z: host[i]=t
    out=[]
    for i in f1:
        if i not in host: out.append(('base',False,i))
    for i in f1:
        if i in host:
            for gg in f2:
                fused=s.loc[2*gg][0]==z or s.loc[2*gg+1][0]==z
                out.append(('world' if not fused else 'fused',fused,gg))
    return out
def job(a):
    part,n=a; rng=random.Random(91+part); roots=g.pool(rng,1500,.3); st=Counter()
    for cut in g.cuts(rng,roots,n,lambda *c: True):
        s0=F.frm(h.encode(*cut))
        for _ in range(8):
            s=s0; e=bis.early(s,[True]*s.n); ok=True
            while True:
                ms=F.moves(s); comp=[m for m in ms if m[1] is None]
                if comp: m=rng.choice(comp)
                else: break
                if F.size(s,m)>2000: ok=False; break
                s,e=bis.lstep(s,e,m); e=bis.early(s,e); s,e=bis.quotient(s,e)
            if not ok: continue
            lits=[m for m in F.moves(s) if at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1)]
            if not lits: st['no both literal']+=1; continue
            m=rng.choice(lits)
            if F.size(s,m)>2000: continue
            K=set(F.alive(s,cutsfree=tuple(s.cuts))); E={i for i in range(s.n) if e[i]}
            if K!=E: st['strict before']+=1; continue
            ks=kinds(s,*m); t,f=bis.lstep(s,e,m); f=bis.early(t,f); assert len(ks)==t.n
            K2=set(F.alive(t,cutsfree=tuple(t.cuts))); E2={i for i in range(t.n) if f[i]}
            W=K2-E2
            if not W: st['NOT CREATED']+=1; continue
            st['created']+=1
            # classify witnesses: kind, side of the old link's tokens (host side = q)
            def lk(i):
                o=ks[i][2]; sd=set()
                for tt in (2*o,2*o+1):
                    r,p=s.loc[tt]
                    sd.add('cut' if r in s.cuts else 'ctx')
                return ks[i][0]
            typ=Counter()
            for i in W:
                kind,fused,o=ks[i]
                sides={('host side' if s.loc[tt][1][0]==m[1] else 'guest side') for tt in (2*o,2*o+1) if s.loc[tt][0] in s.cuts}
                typ[kind+' '+('/'.join(sorted(sides)) or 'context only')]+=1
            st['witness kinds '+'+'.join(sorted(typ))]+=1
    return st
if __name__=='__main__':
    T=Counter()
    with ProcessPoolExecutor(8) as ex:
        for s in ex.map(job,[(p,int(sys.argv[1])) for p in range(8)]): T+=s
    for q,v in sorted(T.items(),key=repr): print(v,q)

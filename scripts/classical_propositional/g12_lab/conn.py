"""Components of final results (mates + context edges). Early results connected? Late results?"""
import sys,random,time
sys.path.insert(0,'.')
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import fast as F
from gen2 import formula,sample
import gen as G
FS2=[('&',1,2),('|',1,2)]
def comps(s):
    n=s.n; seen=[False]*n; c=0; sizes=[]
    for a in range(n):
        if seen[a]: continue
        st=[a]; seen[a]=True; k=0
        while st:
            u=st.pop(); k+=1
            m=s.adj[2*u]|s.adj[2*u+1]
            while m:
                l=m&-m; v=(l.bit_length()-1)//2; m^=l
                if not seen[v]: seen[v]=True; st.append(v)
        sizes.append(k)
    return sizes
def job(a):
    part,secs,B,nmax,mx=a
    rng=random.Random(part*83+9); st=Counter(); t0=time.time(); ex={}
    while time.time()-t0<secs:
        if rng.random()<.6:
            n=rng.randrange(2,nmax+1); A=formula(rng,n)
            L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.5 else 10+l for l in range(n)}
            s0=sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
        else:
            A=rng.choice(FS2); g=G.grow(rng,A,rng.randrange(1,6)); h=G.grow(rng,G.dual(A),rng.randrange(1,6)) if g else None
            s0=G.encode(*g,*h) if g and h else None
        if s0 is None or s0.n>mx: continue
        st['inputs']+=1
        for _ in range(3):
            e=s0; ms=[]; ok=True; conn=True
            while e.cuts:
                m=rng.choice(F.moves(e))
                if F.size(e,m)>B: ok=False; break
                e=F.hub(F.step(e,m)); ms.append(m)
                k=len(comps(e))
                if k>1: conn=False
            if not ok: st['big']+=1; continue
            k=comps(e); st['early connected' if len(k)==1 else 'EARLY DISCONNECTED']+=1
            if len(k)==1 and not conn: st['  some intermediate state disconnected']+=1
            if len(k)>1: ex[(s0.n,len(k),tuple(sorted(k)),repr(A),tuple(ms),repr((s0.seq,s0.loc,s0.adj)))]=1
            s=s0; ok=True
            for m in ms:
                if F.size(s,m)>1500: ok=False; break
                s=F.step(s,m)
            if ok:
                s=F.hub(s); k2=len(comps(s)); st['late connected' if k2==1 else 'late disconnected']+=1
                if s.n>e.n: st['   strict, late '+('connected' if k2==1 else 'disconnected')]+=1
    return st,sorted(ex,key=lambda q:(q[0],q[1]))[:2]
if __name__=='__main__':
    tot=Counter(); secs,B,nm,mx=map(int,sys.argv[1:5]); exs=[]
    with ProcessPoolExecutor(8) as ex:
        for s,e in ex.map(job,[(i,secs,B,nm,mx) for i in range(8)]): tot+=s; exs+=e
    for q,v in sorted(tot.items()): print(q,v)
    for e in sorted(exs,key=lambda q:(q[0],q[1]))[:3]: print(*e,sep='\n   ')

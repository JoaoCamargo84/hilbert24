import sys,random,time
import gen as G, gen2, fast as F, bis
from collections import Counter
from keep2 import at
from split import freehub
from origin import origins
def side(s,t):
    r,p=s.loc[t]
    return 'XY'[p[0]] if r in s.cuts else ('ctx%d'%r)
def show(s,i): return '%s%s~%s%s'%(s.loc[2*i],side(s,2*i),s.loc[2*i+1],side(s,2*i+1))
rng=random.Random(4000+int(sys.argv[1])); t0=time.time(); found=0
while time.time()-t0<100 and found<1:
    n=rng.randrange(2,6); A=gen2.formula(rng,n)
    L={l:rng.choice((1,-1,2,-2,3)) if rng.random()<.6 else 10+l for l in range(n)}
    s0=gen2.sample(rng,A,L,rng.choice((.4,.7,1)),rng.choice((.4,.7,1)))
    if s0 is None or s0.n>40: continue
    for _ in range(3):
        s=s0; e=bis.early(s,[True]*s.n)
        while s.cuts:
            m=rng.choice(F.moves(s))
            if F.size(s,m)>2500: break
            if m[1] is not None and at(s,range(s.n),m[0],0) and at(s,range(s.n),m[0],1):
                z,q=m; E={i for i in range(s.n) if e[i]}; P=set(F.alive(s,cutsfree=tuple(s.cuts)))
                if P>E:
                    Hs={i for i in range(s.n) if any(s.loc[t][0]==z and s.loc[t][1][0]==q for t in (2*i,2*i+1))}
                    Gs={i for i in range(s.n) if any(s.loc[t][0]==z and s.loc[t][1][0]==1-q for t in (2*i,2*i+1))}
                    Bs=[i for i in range(s.n) if i not in Hs and i not in Gs]
                    a1=freehub(s,sorted(set(Bs)|Hs)); a2=freehub(s,sorted(set(Bs)|Gs))
                    if not P<=(a1|a2) and found<1:
                        found+=1
                        print('A',A,'cut',z,'host side','XY'[q],'cuts',s.cuts,'seq',{c:s.seq[c] for c in s.cuts})
                        print('outside:',[show(s,i) for i in sorted(P-(a1|a2))],'late-only' if (P-(a1|a2))-E else 'in E')
                        print('hosts',[show(s,i) for i in sorted(Hs)][:6]); print('guests',[show(s,i) for i in sorted(Gs)][:6])
                        u=min(P-(a1|a2))
                        for tt in (2*u,2*u+1):
                            nb=[j for j in range(2*s.n) if s.adj[tt]>>j&1 and j//2 in P]
                            print('  token',s.loc[tt],'neighbours in P:',[(s.loc[j],'H' if j//2 in Hs else 'G' if j//2 in Gs else 'B') for j in nb])
                        t,f=bis.lstep(s,e,m); f=bis.early(t,f)
                        E2={i for i in range(t.n) if f[i]}; P2=set(F.alive(t,cutsfree=tuple(t.cuts))) if t.cuts else set(F.alive(t))
                        og=origins(s,*m); print('after: strict',P2>E2,'witness origins',Counter((og[i][0],'h:'+('E' if og[i][1] in E else 'W' if og[i][1] in P else 'd') if og[i][1] is not None else '', 'l:'+('E' if og[i][2] in E else 'W' if og[i][2] in P else 'd')) for i in P2-E2))
                        break
            t,f=bis.lstep(s,e,m); f=bis.early(t,f); s,e=bis.quotient(t,f)
        if found: break

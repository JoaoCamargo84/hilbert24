"""Depth-first search over runs in which no late host is dead. Reports the deepest prefixes and why they stop."""
import sys,random,time
import gen as G, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from realize import realize
from tight6 import VAR,A,L,f
def opts(s,e):
    ok=[];no=[]
    for m in F.moves(s):
        z,q=m
        if q is None: ok.append(m); continue
        hosts=[i for i in F.side(s,z,q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
        oth=[i for i in F.side(s,z,1-q) if s.loc[2*i][0]==z or s.loc[2*i+1][0]==z]
        d=sum(1 for i in hosts if not e[i])
        if d or (not hosts and oth): no.append((m,d,len(hosts),len(oth)))
        else: ok.append(m)
    return ok,no
def names(s0,ms):
    """node paths of the moves"""
    nm={s0.cuts[0]:''}; seq=dict(s0.seq); out=[]
    for z,q in ms:
        out.append(nm[z]+('' if q is None else ':'+'XY'[q])); fa,fb=seq[z][1:]
        if q is None:
            new=max(seq)+1; del seq[z]
            for i in (0,1): seq[new+i]=('&',fa[1+i],fb[1+i]); nm[new+i]=nm[z]+str(i)
        else: del seq[z]
    return out
def search(s0,rng,secs,cap,st):
    t0=time.time(); best=(-1,None,None); tight=[]
    while time.time()-t0<secs:
        s=s0; e=bis.early(s,[True]*s.n); ms=[]
        while s.cuts:
            s,e=bis.quotient(s,e)
            ok,no=opts(s,e)
            if not ok:
                st['stuck after %d'%len(ms)]+=1
                if len(ms)>best[0]: best=(len(ms),names(s0,ms),[(names(s0,ms+[m])[-1],d,h,o) for m,d,h,o in no])
                break
            m=rng.choice(ok)
            if (m[1] is None and 3*s.n>cap) or (m[1] is not None and F.size(s,m)>cap): st['big after %d'%len(ms)]+=1; break
            ms.append(m); s,e=bis.lstep(s,e,m); e=bis.early(s,e)
        else:
            t=all(e[i] for i in F.alive(s)); st['complete run without dead hosts, tight %s'%t]+=1
            if t: tight.append(names(s0,ms))
            if len(ms)>=best[0]: best=(len(ms),names(s0,ms),t)
    return best,tight
def job(a):
    name,seed,secs,cap=a; XF,ox,YF,oy=VAR[name]; X=realize(A,1,XF,L,set(ox)); Y=realize(A,-1,YF,L,set(oy)); s=G.encode(X[0],X[1],Y[0],Y[1])
    st=Counter(); r=search(s,random.Random(seed),secs,cap,st); return name,st,r
if __name__=='__main__':
    secs,cap=int(sys.argv[1]),int(sys.argv[2])
    with ProcessPoolExecutor(8) as ex: res=list(ex.map(job,[(n,k,secs,cap) for k in range(2) for n in list(VAR)[:4]]))
    for r in res: print(r[0],dict(sorted(r[1].items()))); print('     ',r[2][0]); print('      tight',r[2][1][:2])

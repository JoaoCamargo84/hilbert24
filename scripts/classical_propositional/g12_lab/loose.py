"""Like strict, but when every move has dead hosts it takes the one with the smallest share of dead hosts. Exact tightness test at the end."""
import sys,random,time
import gen as G, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from strict import opts,names
import strict2
from strict2 import realize2
def one(s0,rng,cap,eps=.1):
    s=s0; e=bis.early(s,[True]*s.n); ms=[]; bad=[]
    while s.cuts:
        s,e=bis.quotient(s,e); ok,no=opts(s,e)
        if ok and not (no and rng.random()<eps/10): m=rng.choice(ok)
        else:
            m,d,h,o=min(no,key=lambda q:(q[1]/max(1,q[2]) if q[2] else 1)+rng.random()*.5); bad.append((m,d,h,o))
        if (m[1] is None and 3*s.n>cap) or (m[1] is not None and F.size(s,m)>cap): return 'big',len(ms),None
        ms.append(m); s,e=bis.lstep(s,e,m); e=bis.early(s,e)
    al=F.alive(s); return ('TIGHT' if all(e[i] for i in al) else 'strict'),len(bad),(names(s0,ms),[(names(s0,ms[:ms.index(m)+1])[-1],d,h,o) for m,d,h,o in bad],len(al),sum(e))
def job(a):
    name,seed,secs,cap,k=a; A,L,XF,ox,YF,oy=strict2.CASES[name]; rng=random.Random(seed); st=Counter(); T=[]; best=None; t0=time.time()
    while time.time()-t0<secs:
        X=realize2(rng,A,1,XF,L,set(ox),k); Y=realize2(rng,A,-1,YF,L,set(oy),k)
        if X is None or Y is None: st['no input']+=1; continue
        s=G.encode(X[0],X[1],Y[0],Y[1]); st['inputs']+=1; t1=time.time()
        while time.time()-t1<secs/3 and time.time()-t0<secs:
            v,b,info=one(s,rng,cap)
            if v=='big': st['big']+=1; continue
            st[v,'leaves with dead hosts',b]+=1
            if v=='TIGHT': T.append((b,info,repr((s.seq,s.cuts,s.loc,s.adj))))
            elif best is None or b<best[0]: best=(b,info)
    return name,st,T[:2],best
if __name__=='__main__':
    secs,cap,k=map(int,sys.argv[1:4]); nms=sys.argv[4:] or list(strict2.CASES)
    with ProcessPoolExecutor(8) as ex: res=list(ex.map(job,[(nms[q%len(nms)],q,secs,cap,k) for q in range(8)]))
    tot={}
    for r in res:
        tot.setdefault(r[0],Counter()).update(r[1])
        for t in r[2]: print('TIGHT',r[0],t[0],t[1])
    for n,c in tot.items(): print(n,{str(q):v for q,v in sorted(c.items(),key=repr)})
    for r in res[:4]: print(r[0],r[3])

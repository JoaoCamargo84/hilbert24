import sys,random,time
import gen as G, fast as F, bis
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from realize import realize
from tsearch import guided
f=lambda *a:[frozenset(x) for x in a]
A=('|',5,('|',('&',('&',0,1),2),('&',3,4))); L={5:1,0:-1,1:2,3:-2,2:3,4:-3}
VAR={'c0,0':(f((0,5),(0,),(1,3),(2,4),(3,),(4,)),f((0,5),(1,3),(2,4)),f((0,1,2),(1,2),(2,),(3,4),(4,),(5,)),[]),
     'c0,0,1':(f((0,5),(0,),(1,3),(1,),(2,4),(3,),(4,)),f((0,5),(1,3),(2,4)),f((0,1,2),(1,2),(2,),(3,4),(4,),(5,)),[]),
     'c0,0,1,2':(f((0,5),(0,),(1,3),(1,),(2,4),(2,),(3,),(4,)),f((0,5),(1,3),(2,4)),f((0,1,2),(1,2),(2,),(3,4),(4,),(5,)),[]),
     'c0 only':(f((0,5),(1,3),(2,4),(3,),(4,)),f((0,5),(1,3),(2,4)),f((0,1,2),(1,2),(2,),(3,4),(4,),(5,)),[]),
     'c0,0 Y3':(f((0,5),(0,),(1,3),(2,4),(3,),(4,)),f((0,5),(1,3),(2,4)),f((0,1,2),(1,2),(2,),(3,4),(3,),(4,),(5,)),[])}
def job(a):
    name,seed,secs,cap=a; XF,ox,YF,oy=VAR[name]; X=realize(A,1,XF,L,set(ox)); Y=realize(A,-1,YF,L,set(oy)); s=G.encode(X[0],X[1],Y[0],Y[1])
    rng=random.Random(seed); st=Counter(); t0=time.time(); best=[]
    while time.time()-t0<secs:
        r=guided(rng,s,cap,.97)
        if r is None: st['big']+=1; continue
        st['runs']+=1; st['dead at %d leaves'%len(r[2])]+=1
        if r[0]: st['TIGHT']+=1; best.append((len(r[2]),r[1],r[2]))
        else: best.append((len(r[2])+100,r[1],r[2]))
    best.sort(key=lambda q:q[0]); return name,st,best[:2]
if __name__=='__main__':
    secs,cap=int(sys.argv[1]),int(sys.argv[2])
    with ProcessPoolExecutor(8) as ex:
        res=list(ex.map(job,[(n,k,secs,cap) for k in range(8//4) for n in list(VAR)[:4]]))
    for r in res: print(r[0],dict(r[1])); [print('     ',b) for b in r[2]]

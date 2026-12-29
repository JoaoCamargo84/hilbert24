import sys,random,io,contextlib
import gen as G, fast as F, bis
import strict2
from strict2 import CASES,realize2,A1,L1,f
from tracer import trace
CASES['core0']=(A1,L1,f((0,5),(1,3),(2,4),(3,),(4,),(9,)),f((0,5),(1,3),(2,4)),f((5,),(9,),(0,1,2),(1,2),(2,),(3,4),(4,)),[])
if __name__=='__main__':
    name=sys.argv[1]; k=int(sys.argv[2]); order=sys.argv[3].split(',')
    for seed in range(int(sys.argv[4])):
        A,L,XF,ox,YF,oy=CASES[name]; rng=random.Random(seed)
        X=realize2(rng,A,1,XF,L,set(ox),k); Y=realize2(rng,A,-1,YF,L,set(oy),k)
        if X is None or Y is None: print('no input'); continue
        s=G.encode(X[0],X[1],Y[0],Y[1]); print('seed',seed,'links',X[0].n,Y[0].n,'closed',len(F.alive(s))==s.n)
        r=trace(s,order,{},3); print('stopped at',r)

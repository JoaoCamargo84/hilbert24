import sys,random
import gen as G, fast as F, bis
from realize import derive,joinat,contract,D,T
from strict2 import A1,L1,f
fs=frozenset
def realize3(A,s,prefs,L,ones,joins=None):
    ds=[derive(A,s,[fs(p) for p in pr],L,ones) for pr in prefs]
    acc=ds.pop(0); done={q for q,_ in acc.inst}; k=0
    for d in ds:
        want=joins[k] if joins else None; k+=1
        best=next(((i,j) for i,(q,c) in enumerate(acc.inst) for j,(q2,c2) in enumerate(d.inst) if q==q2 and c is not None and c2 is not None and (want is None or q==fs(want))),None)
        if best is None: return None
        done|={q for q,_ in d.inst}; i,j=best; x,r=T(acc.x,acc.inst[i][1],d.x,d.inst[j][1]); acc.inst[i][1]=r
        acc=D(x,joinat(acc.at,d.at),acc.inst+[z for m,z in enumerate(d.inst) if m!=j]); contract(acc)
    return acc.x,acc.at[A][0],done
S=9
XP=[[(0,5),(1,3),(2,4),(3,),(4,),(S,)],[(3,),(4,),(S,),(0,5),(1,3),(2,4)]]
YP=[[(5,),(S,),(0,1,2),(3,4),(1,2),(2,),(4,)],[(5,),(0,1,2),(3,4),(S,),(1,2),(2,),(4,)],[(5,),(1,2),(4,),(S,),(0,1,2),(2,),(3,4)],[(5,),(2,),(4,),(S,),(0,1,2),(1,2),(3,4)]]
JX=[(S,)]; JY=[(5,)]*3
def inp():
    X=realize3(A1,1,XP,L1,set(f((0,5),(1,3),(2,4))),JX); Y=realize3(A1,-1,YP,L1,set(),JY)
    return X,Y,G.encode(X[0],X[1],Y[0],Y[1])
if __name__=='__main__':
    from tracer import trace
    from chi import joins
    X,Y,s=inp(); print('links',X[0].n,Y[0].n,'closed',len(F.alive(s))==s.n,sorted(map(sorted,X[2])),sorted(map(sorted,Y[2])),'chi',s.n-joins(s))
    for o in (sys.argv[1:] or [',1,11,110,1100,11000,0,11001,1101,111,1110,1111,10']):
        print(o); r=trace(s,o.split(','),{},3); print('stopped at',r)

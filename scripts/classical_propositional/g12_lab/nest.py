import sys
import gen as G, fast as F, bis
from six3 import AX,T,Pr,W
from realize3 import realize3,YP,JY
from strict2 import A1,L1,f
S=9
# literals: c=1, a0=-1, a1=2, a3=-2, a2=3, a4=-3, s=4
B=('&',-2,-3); C01=('&',-1,2); C=('&',C01,3); Wf=('|',C,B); V=('&',4,Wf)
def xnest():
    x0,z0,zc=AX(-1)            # {a0,c}: a0=-1, c=1
    x1,o1,o3=AX(2)             # {a1,a3}
    x2,t2,t4=AX(3)             # {a2,a4}
    y,r01=T(x0,z0,x1,o1)       # a0&a1
    y,rC=T(y,r01,x2,t2)        # C
    y,rw=W(y,rC,0,B)           # w'' = C or B
    s1,i1,j1=AX(4); s2,i2,j2=AX(4)   # s', s''
    ss,cs=T(s1,j1,s2,j2)
    y,rv2=T(ss,i2,y,rw)        # v''
    # T_w'
    p1,a1,b1=AX(-2); p2,a2,b2=AX(-2); p,cp=T(p1,b1,p2,b2)       # a3'' , a3'
    q1,d1,e1=AX(-3); q2,d2,e2=AX(-3); q,cq=T(q1,e1,q2,e2)       # a4'' , a4'
    tw,rB=T(p,a1,q,d1)                                           # B'(3'',4'')
    tw,rw1=W(tw,rB,1,C)                                          # w'
    t4b,rv1=T(y,i1,tw,rw1)                                       # v' = s' & w'
    t4b=G.ctr(t4b,t4,d2); t4b=G.ctr(t4b,o3,a2)                   # contract a4~a4', a3~a3'
    k3,l3,m3=AX(-2); z1,rBb=T(k3,l3,t4b,t4)                      # B'^b = a3^b & {a4,a4'}
    k4,l4,m4=AX(-3); z2,rBc=T(z1,o3,k4,l4)                       # B'^c = {a3,a3'} & a4^c
    z2=G.ctr(z2,rBb,rBc); z2,rwa=W(z2,rBb,1,C)
    s0,i0,j0=AX(4); x,rva=T(s0,i0,z2,rwa)
    x=G.ctr(x,rva,rv1); x=G.ctr(x,rva,rv2)
    x,r=Pr(x,zc,rva); return x,r
def inp():
    X,i=xnest(); Y=realize3(A1,-1,YP,L1,set(),JY)
    return (X,i),Y,G.encode(X,i,Y[0],Y[1])
if __name__=='__main__':
    from trace2 import trace2
    from chi import joins
    X,Y,s=inp(); print('links',X[0].n,Y[0].n,'closed',len(F.alive(s))==s.n,'chi',s.n-joins(s), X[0].roots[X[1]]==A1)
    NM={'':'root','0':'c','1':'v','10':'s','11':'w','110':"C'",'1100':'01','11000':'a0','11001':'a1','1101':'a2','111':"B'",'1110':'a3','1111':'a4'}
    for o in (sys.argv[1:] or [',1,11,110,1100,11000,0,11001,1101,111,1110,1111,10']): trace2(s,o.split(','),names=NM)

"""Can a compound step move before an unrelated literal in a late run?"""
import bis,fast as F,gen2,sizes,random,strict
from collections import Counter
from keep2 import at

# Use the path in the original cut. New addresses depend on which cut ran first.
def ordered(s,t,cap):
    st=s;e=bis.early(s,[True]*s.n);c=[1]*s.n;nm={'':s.cuts[0]}
    for p in t:
        if ':' in p:
            p,q=p.split(':');q='XY'.index(q)
        else:q=None
        m=(nm[p],q)
        if F.size(st,m)>cap:return
        if q is None:
            new=max(st.seq)+1
            for d in (0,1):nm[p+str(d)]=new+d
        st,e,c=sizes.advance(st,e,c,m)
    return sum(c[i] for i,b in enumerate(e) if b),sum(c[i] for i in F.alive(st))

def test(rng,s,st):
    state=s;ms=[]; e=bis.early(s,[True]*s.n)
    while state.cuts:
        moves=[m for m in F.moves(state) if F.size(state,m)<=900]
        if not moves:return
        m=rng.choice(moves)
        ms.append(m)
        state,e=bis.lstep(state,e,m)
        state,e=bis.quotient(state,bis.early(state,e))
    t=strict.names(s,ms)
    pairs=[i for i in range(1,len(t)) if ':' in t[i-1] and ':' not in t[i]]
    if not pairs:return
    a=ordered(s,t,900)
    if not a:return
    for i in pairs:
        u=t[:];u[i-1],u[i]=u[i],u[i-1]
        b=ordered(s,u,1300)
        if not b:st['cap']+=1;continue
        st[(b[0]>a[0])-(b[0]<a[0]),(b[1]>a[1])-(b[1]<a[1])]+=1
        if b[1]<a[1] and not st['shown']:
            st['shown']+=1; print('smaller late',s.seq,t,u,a,b,flush=True)
        if a[0]==a[1]:st['tight',(b[1]>a[1])-(b[1]<a[1])]+=1

def check():
    st=Counter();rng=random.Random(12576)
    for i in range(1100):
        n=rng.randrange(3,6);A=gen2.formula(rng,n)
        lab={i:rng.choice((1,-1,2,-2,3,10+i)) for i in range(n)}
        s=gen2.sample(rng,A,lab,rng.choice((.65,1)),rng.choice((.65,1)))
        if s is None or s.n>30:continue
        st['inputs']+=1
        test(rng,s,st)
    print(dict(st))

if __name__=='__main__':check()

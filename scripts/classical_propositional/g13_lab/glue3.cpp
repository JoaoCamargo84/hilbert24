// Clause model after opening V. For every alive family: is there alpha0 with Sat(alpha0) + Y_G unsatisfiable?
// X clauses positive (kappa=1 over c1+G, kappa=2 over c2+G, each meets V), Y clauses negative (over V, or over one component of G).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
struct N{int l,r; bool conj; u s;}; // X-view
vector<N> nd; int nl;
vector<string> gen(int n){ static map<int,vector<string>> memo; if(memo.count(n))return memo[n];
 vector<string> v; if(n==1){v={"."};return memo[n]=v;}
 set<string> s; for(int a=1;a<=n/2;a++) for(auto&x:gen(a)) for(auto&y:gen(n-a)){ string p=x,q=y; if(p>q) swap(p,q); s.insert("("+p+q+")"); }
 v.assign(s.begin(),s.end()); return memo[n]=v;}
int parse(const string&s,int&i){ int id=nd.size(); nd.push_back({-1,-1,false,0}); if(s[i]=='.'){i++; nd[id].s=1u<<(nl++); return id;} i++; int a=parse(s,i),b=parse(s,i); i++; nd[id].l=a;nd[id].r=b;nd[id].s=nd[a].s|nd[b].s; return id;}
// resolved nonempty-or-empty subsets: X side: one child at conj; Y side: one child at disj
void res(int k,bool xs,vector<u>&o){ if(nd[k].l<0){o={0,nd[k].s};return;} vector<u>a,b; res(nd[k].l,xs,a);res(nd[k].r,xs,b); set<u> s; bool one= xs?nd[k].conj:!nd[k].conj; if(one){for(u x:a)s.insert(x);for(u x:b)s.insert(x);} else for(u x:a)for(u y:b)s.insert(x|y); o.assign(s.begin(),s.end()); }
int main(int c,char**v){ int n=atoi(v[1]); long lim= c>2?atol(v[2]):200000000; mt19937_64 rng(7);
 for(auto&t:gen(n)){ nd.clear(); nl=0; int i=0; parse(t,i); vector<int> in; for(int k=0;k<(int)nd.size();k++) if(nd[k].l>=0) in.push_back(k);
  for(u ops=0;ops<(1u<<in.size());ops++){ if(ops&1) continue; for(size_t j=0;j<in.size();j++) nd[in[j]].conj=ops>>j&1;
   for(int V:in){ if(!nd[V].conj) continue; bool ok=true; for(int k:in) if(k!=V&&(nd[k].s&nd[V].s)==nd[V].s&&nd[k].conj) ok=false; if(!ok) continue;
    u G=((1u<<n)-1)&~nd[V].s; u c1=nd[nd[V].l].s,c2=nd[nd[V].r].s; vector<u> X,Y,X1,X2,YV,YG; res(0,true,X); res(0,false,Y);
    for(u x:X) if(x&nd[V].s){ if((x&G)&&!(__builtin_popcount(x)==2)) continue; if(!(x&c2)) X1.push_back(x); else if(!(x&c1)) X2.push_back(x);} for(u y:Y) if(y){ if(!(y&G)) YV.push_back(y); else if(!(y&nd[V].s)) YG.push_back(y);} 
    vector<u> MX,MY; for(u x:X){bool mx=true; for(u z:X) if((x&~z)==0&&z!=x) mx=false; if(mx) MX.push_back(x);} for(u x:Y){bool mx=true; for(u z:Y) if((x&~z)==0&&z!=x) mx=false; if(mx) MY.push_back(x);}
    int a=X1.size(),b=X2.size(),d=YV.size(),e=YG.size(),tot=a+b+d+e; bool all= tot<40&&(1ull<<tot)<=(ull)lim; ull its=all?(1ull<<tot):lim; ull fam=0,bad=0; string ex;
    for(ull it=0;it<its;it++){ ull m=all?it:(rng()&((1ull<<tot)-1)); if(!all){ m&=rng(); if(rng()&1) m&=rng(); }
      u p1=0,p2=0,qv=0,qg=0; vector<u> P,Q; for(int j=0;j<a;j++) if(m>>j&1){p1|=X1[j];P.push_back(X1[j]);} for(int j=0;j<b;j++) if(m>>(a+j)&1){p2|=X2[j];P.push_back(X2[j]);}
      for(int j=0;j<d;j++) if(m>>(a+b+j)&1){qv|=YV[j];Q.push_back(YV[j]);} int q0=Q.size(); for(int j=0;j<e;j++) if(m>>(a+b+d+j)&1){qg|=YG[j];Q.push_back(YG[j]);}
      if((p1|p2)!=(1u<<n)-1) continue; if(qv!=nd[V].s||qg!=G) continue; // all leaves used on both sides, V covered
      // lifting at conjunctions inside G and V in the same copy, X side
      bool good=true; for(int k:in) if(nd[k].conj&&k!=V){ u l=nd[nd[k].l].s,r=nd[nd[k].r].s; for(u z:{p1,p2}) if(((z&l)!=0)!=((z&r)!=0)) good=false; }
      if(!good) continue;
      for(u I:MX){ bool h=false; for(u x:P) if((x&~I)==0){h=true;break;} if(!h){good=false;break;} } if(!good) continue;
      for(u I:MY){ bool h=false; for(u y:Q) if((y&~I)==0){h=true;break;} if(!h){good=false;break;} } if(!good) continue;
      fam++;
      bool found=false; for(u al=0;al<(1u<<n)&&!found;al++){ bool uns=true; for(u ta=0;ta<(1u<<n)&&uns;ta++){ bool vio=false; for(u x:P) if((x&al)&&!(x&ta)){vio=true;break;} if(!vio) for(int j=0;j<(int)Q.size();j++){u y=Q[j]; if((y&~ta)==0&&(j>=q0||(y&~al))){vio=true;break;}} if(!vio) uns=false; } if(uns) found=true; }
      if(!found){ bad++; if(ex.empty()){ for(u x:P){ex+=" X{";for(int z=0;z<n;z++)if(x>>z&1)ex+=to_string(z);ex+="}";} for(u y:Q){ex+=" Y{";for(int z=0;z<n;z++)if(y>>z&1)ex+=to_string(z);ex+="}";} } }
    }
    printf("%s ops %x V %x c1 %x c2 %x clauses %d %s families %llu bad %llu %s\n",t.c_str(),ops,nd[V].s,c1,c2,tot,all?"all":"sample",fam,bad,ex.c_str()); fflush(stdout);
   }}}
}

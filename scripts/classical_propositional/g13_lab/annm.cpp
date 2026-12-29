#include "core.h"
// ann n seed seconds [maxpieces]: anneal over formulas, families and runs with the exact criterion
int build(vector<int> ls,int op){ if(ls.size()==1){T.push_back({-1,-1,-1,ls[0],-1,(M)1<<ls[0]});return T.size()-1;}
  shuffle(ls.begin(),ls.end(),R); int k=1+R()%(ls.size()-1); vector<int>a(ls.begin(),ls.begin()+k),b(ls.begin()+k,ls.end());
  int x=build(a,(R()%3)?1-op:op),y=build(b,(R()%3)?1-op:op); T.push_back({op,x,y,-1,-1,T[x].mask|T[y].mask}); int v=T.size()-1; T[x].par=v;T[y].par=v; return v;}
M randsub(M cl){ M u=0; int d=15+R()%60; while(!u) for(int i=0;i<n;i++) if((cl>>i&1)&&(int)(R()%100)<d) u|=(M)1<<i; return u; }
Pc mk(int s,M u){ Pc p{s,u,false}; if(__builtin_popcount(u)==2){ int a=__builtin_ctz(u),b=__builtin_ctz(u&(u-1)); if(lab[a]!=lab[b]&&R()%2) p.link=true; } return p; }

int mode=1; // 1: connectives first, 2: near connectives-first (one pending compound, all hosts of one side are links into it)
bool shape(){ for(int i=0;i<m;i++) if(T[ord[i]].op<0){ int z=T[ord[i]].leaf; vector<int> pend; for(size_t v=0;v<T.size();v++) if(T[v].op>=0&&tm_[v]>i+1){ int p=T[v].par; if(p<0||tm_[p]<=i) pend.push_back(v); }
    if(pend.empty()) continue; if(mode==1) return false; if(pend.size()>1) return false; bool good=false; for(int s=0;s<2;s++){ bool all=true; for(auto&p:P) if(p.s==s&&(p.u>>z&1)){ if(!p.link||!((p.u&~((M)1<<z))&T[pend[0]].mask)) all=false; } if(all) good=true; } if(!good) return false; } return true; }
int main(int c,char**a){ int nl=atoi(a[1]); R.seed(atoi(a[2])*7919+nl); double lim=atof(a[3]); int maxp=c>4?atoi(a[4]):16; double per=c>5?atof(a[5]):6; mode=c>6?atoi(a[6]):1; shareAll=c>7?atoi(a[7]):0; auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long long ev=0,rs=0; double gbest=1e18; set<string> seen; int found=0;
  while(el()<lim){ rs++; T.clear(); vector<int> ls(nl); iota(ls.begin(),ls.end(),0); root=build(ls,0); fin(); bool cj=false; for(auto&d:T) if(d.op==1) cj=true; if(!cj) continue; for(int i=0;i<n;i++) lab[i]=R()%2;
    P.clear(); for(int s=0;s<2;s++) for(M cl:CL[s]){ bool h=false; for(auto&p:P) if(p.s==s&&!(p.u&~cl)) h=true; if(!h) P.push_back(mk(s,randsub(cl))); }
    int tr=0; while(!families()&&tr++<300){ int s=R()%2; P.push_back(mk(s,randsub(CL[s][R()%CL[s].size()]))); if((int)P.size()>maxp) P.erase(P.begin()+R()%P.size()); } if(!families()) continue;
    ord.clear(); vector<char> dn(T.size(),0); M tx=0; for(auto&p:P) tx|=p.u; vector<int> items; for(size_t v=0;v<T.size();v++) if(T[v].op>=0||(tx&T[v].mask)) items.push_back(v);
    while(ord.size()<items.size()){ vector<int> av; for(int v:items) if(!dn[v]&&(T[v].par<0||dn[T[v].par])) av.push_back(v); vector<int> cs; for(int v:av) if(T[v].op>=0) cs.push_back(v); if(!cs.empty()) av=cs; int v=av[R()%av.size()]; dn[v]=1; ord.push_back(v);} setT(); cap=1e18; double E=energy(); ev++; double t1=el();
    while(el()-t1<per&&el()<lim&&E>1e-12){ double temp=0.6*(1-(el()-t1)/per)+0.01; auto o0=ord; auto p0=P; int r=R()%10; if(r<5){ int i=R()%m,j=R()%m; if(i==j) continue; int v=ord[i]; ord.erase(ord.begin()+i); ord.insert(ord.begin()+j,v); setT(); if(!order_ok()||!shape()){ ord=o0; setT(); continue; } }
      else { if(r<7&&(int)P.size()<maxp){ int s=R()%2; Pc p=mk(s,randsub(CL[s][R()%CL[s].size()])); if(find(P.begin(),P.end(),p)!=P.end()) continue; P.push_back(p); } else if(r<8){ P.erase(P.begin()+R()%P.size()); } else { int i=R()%P.size(); int s=P[i].s; Pc p; if(R()%3==0){ p=mk(s,P[i].u); } else if(R()%2){ M u=P[i].u^((M)1<<(R()%n)); bool ok=false; if(u) for(M cl:CL[s]) if(!(u&~cl)) ok=true; if(!ok){ P=p0; continue; } p=mk(s,u);} else p=mk(s,randsub(CL[s][R()%CL[s].size()])); if(find(P.begin(),P.end(),p)!=P.end()) { P=p0; continue; } P[i]=p; }
        if(!families()){ P=p0; continue; } order_fix(); if(!order_ok()||!shape()){ P=p0; ord=o0; setT(); continue; } }
      double u=(R()%1000000+1)/1e6; cap=E-temp*log(u); double e=energy(); ev++; if(e<=cap) E=e; else { ord=o0; P=p0; setT(); } }
    if(E<gbest){ gbest=E; }
    if(E<1e-12){ // drop pieces as long as the run stays tight
      bool ch=true; while(ch){ ch=false; for(size_t i=0;i<P.size();i++){ auto p0=P; auto o0=ord; P.erase(P.begin()+i); if(families()){ order_fix(); cap=1e-9; if(order_ok()&&shape()&&energy()<1e-12){ ch=true; break; } } P=p0; ord=o0; setT(); } }
      string o=show(root)+" X "+pcs(0)+" Y "+pcs(1)+" run"+runs(); if(seen.insert(o).second){ found++; printf("TIGHT %d pieces %s\n",(int)P.size(),o.c_str()); fflush(stdout); } } }
  printf("n=%d seed %s: %lld evaluations, %lld restarts, %d tight, best %.4f\n",nl,a[2],ev,rs,found,gbest); }

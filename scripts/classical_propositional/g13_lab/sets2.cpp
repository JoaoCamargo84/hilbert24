// Worst case of the dead-host bound over all sets of couples allowed by the resolutions.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
struct N{int l,r; bool conj; u s;}; vector<N> nd; int nl;
vector<string> gen(int n){ static map<int,vector<string>> memo; if(memo.count(n))return memo[n];
 vector<string> v; if(n==1){v={"."};return memo[n]=v;}
 set<string> s; for(int a=1;a<=n/2;a++) for(auto&x:gen(a)) for(auto&y:gen(n-a)){ string p=x,q=y; if(p>q) swap(p,q); s.insert("("+p+q+")"); }
 v.assign(s.begin(),s.end()); return memo[n]=v;}
int parse(const string&s,int&i){ int id=nd.size(); nd.push_back({-1,-1,false,0}); if(s[i]=='.'){i++; nd[id].s=1u<<(nl++); return id;} i++; int a=parse(s,i),b=parse(s,i); i++; nd[id].l=a;nd[id].r=b;nd[id].s=nd[a].s|nd[b].s; return id;}
void mx(int k,bool xs,vector<u>&o){ if(nd[k].l<0){o={nd[k].s};return;} vector<u>a,b; mx(nd[k].l,xs,a);mx(nd[k].r,xs,b); o.clear(); bool one= xs?nd[k].conj:!nd[k].conj; if(one){o=a;o.insert(o.end(),b.begin(),b.end());} else for(u x:a)for(u y:b)o.push_back(x|y);}
int main(int c,char**v){ int n=atoi(v[1]); bool res=c>2&&atoi(v[2]);
 for(auto&t:gen(n)){ nd.clear(); nl=0; int i=0; parse(t,i); vector<int> in; for(int k=0;k<(int)nd.size();k++) if(nd[k].l>=0) in.push_back(k); int m=in.size();
  double NN=1; for(int j=1;j<=2*n-1;j++) NN*=j; for(int k:in) NN/=2*__builtin_popcount(nd[k].s)-1; NN*=pow(2,n);
  for(u ops=0;ops<(1u<<m);ops++){ if(ops&1) continue; for(int j=0;j<m;j++) nd[in[j]].conj=ops>>j&1;
   auto lca=[&](int a,int b){int best=-1,sz=99; for(int k:in) if((nd[k].s>>a&1)&&(nd[k].s>>b&1)&&__builtin_popcount(nd[k].s)<sz){sz=__builtin_popcount(nd[k].s);best=k;} return best;};
   for(int V:in){ if(!nd[V].conj) continue; bool ok=true; for(int k:in) if(k!=V&&(nd[k].s&nd[V].s)==nd[V].s&&nd[k].conj) ok=false; if(!ok) continue;
    u Vs=nd[V].s, G=((1u<<n)-1)&~Vs; vector<array<int,2>> EX,EY; // b=n for context
    for(int a=0;a<n;a++){ if(Vs>>a&1) EX.push_back({a,n}); EY.push_back({a,n}); for(int b=a+1;b<n;b++){ if(!nd[lca(a,b)].conj){ if((Vs>>a&1)||(Vs>>b&1)) EX.push_back({a,b}); } else EY.push_back({a,b}); } }
    auto cp=[&](array<int,2> e){int k=0; for(int j:in) if(!(nd[j].s>>e[0]&1)&&!(e[1]<n&&(nd[j].s>>e[1]&1))) k++; return pow(3,k);};
    vector<u> MV,MY; mx(V,true,MV); mx(0,false,MY);
    auto fits=[&](vector<array<int,2>>&E,u S,vector<u>&M){ u cov=0; for(size_t j=0;j<E.size();j++) if(S>>j&1){cov|=1u<<E[j][0]; if(E[j][1]<n) cov|=1u<<E[j][1];} if(cov!=(1u<<n)-1) return false;
      if(res) for(u I:M){ bool h=false; for(size_t j=0;j<E.size()&&!h;j++) if(S>>j&1){ if((I>>E[j][0]&1)&&(E[j][1]==n||(I>>E[j][1]&1))) h=true; } if(!h) return false; } return true; };
    auto minimal=[&](vector<array<int,2>>&E,vector<u>&M){ vector<u> o; for(u S=0;S<(1u<<E.size());S++){ if(!fits(E,S,M)) continue; bool mn=true; for(size_t j=0;j<E.size()&&mn;j++) if((S>>j&1)&&fits(E,S&~(1u<<j),M)) mn=false; if(mn) o.push_back(S);} return o; };
    vector<u> SX=minimal(EX,MV),SY=minimal(EY,MY); double worst=1e300; u wx=0,wy=0;
    vector<double> cx,cy; for(auto e:EX) cx.push_back(cp(e)); for(auto e:EY) cy.push_back(cp(e));
    vector<double> W(1<<n); int full=(1<<n)-1;
    auto bip=[&](u sx,u sy){ vector<int> col(n,-1); vector<vector<int>> ad(n); for(size_t j=0;j<EX.size();j++) if((sx>>j&1)&&EX[j][1]<n){ad[EX[j][0]].push_back(EX[j][1]);ad[EX[j][1]].push_back(EX[j][0]);} for(size_t j=0;j<EY.size();j++) if((sy>>j&1)&&EY[j][1]<n){ad[EY[j][0]].push_back(EY[j][1]);ad[EY[j][1]].push_back(EY[j][0]);}
      for(int a=0;a<n;a++) if(col[a]<0){ col[a]=0; vector<int> st={a}; while(!st.empty()){int x=st.back();st.pop_back(); for(int y:ad[x]){ if(col[y]<0){col[y]=1-col[x];st.push_back(y);} else if(col[y]==col[x]) return false; }}} return true; };
    long np=0;
    for(u sx:SX) for(u sy:SY){ if(!bip(sx,sy)) continue; np++; fill(W.begin(),W.end(),0); W[0]=1; for(int S=0;S<=full;S++){ double w=W[S]; if(w==0) continue; for(int z=0;z<n;z++) if(!(S>>z&1)){ double h1=0,h2=0;
        for(size_t j=0;j<EX.size();j++) if(sx>>j&1){ int a=EX[j][0],b=EX[j][1]; if(a!=z&&b!=z) continue; int o=a==z?b:a; if(o<n&&(S>>o&1)) continue; h1+=cx[j]; }
        for(size_t j=0;j<EY.size();j++) if(sy>>j&1){ int a=EY[j][0],b=EY[j][1]; if(a!=z&&b!=z) continue; int o=a==z?b:a; if(o<n&&(S>>o&1)) continue; h2+=cy[j]; }
        double nw=w*(1+max(h1,h2)*w); if(nw>W[S|1<<z]) W[S|1<<z]=nw; } }
      double D=0; for(int g=0;g<n;g++) if(G>>g&1) for(int S=0;S<=full;S++) if(!(S>>g&1)&&W[S]>0){ double h=0; for(size_t j=0;j<EY.size();j++) if(sy>>j&1){ int a=EY[j][0],b=EY[j][1]; if(a!=g&&b!=g) continue; int o=a==g?b:a; if(o<n&&(S>>o&1)) continue; h+=cy[j]/3; } D=max(D,h*W[S]); }
      if(D<worst){worst=D;wx=sx;wy=sy;} }
    string p=" X"; for(size_t j=0;j<EX.size();j++) if(wx>>j&1) p+=" "+to_string(EX[j][0])+(EX[j][1]<n?"~"+to_string(EX[j][1]):""); p+=" | Y"; for(size_t j=0;j<EY.size();j++) if(wy>>j&1) p+=" "+to_string(EY[j][0])+(EY[j][1]<n?"~"+to_string(EY[j][1]):"");
    printf("%s ops %x V %x N %.0f min sets %zu %zu pairs %ld ratio %.4g D %.4g%s\n",t.c_str(),ops,Vs,NN,SX.size(),SY.size(),np,worst/NN,worst,p.c_str()); fflush(stdout);
   }}}
}

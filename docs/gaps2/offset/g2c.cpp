// as g2.cpp, but outputs F + alpha*logH not needed: prints F at ~400 log-spaced H in [1e6, N] via prefix sums.
#include <bits/stdc++.h>
using namespace std; typedef long double ld;
static int nu(const vector<long long>& S,long long p){set<long long>s;for(auto x:S)s.insert(((x%p)+p)%p);return s.size();}
static ld rp(long long k1,long long k2,long long x,long long p){vector<long long>S={0,k1,x,x+k2},A={0,k1},B={0,k2};
 ld q=1.0L/p,num=(1-nu(S,p)*q)/powl(1-q,4),den=((1-nu(A,p)*q)/powl(1-q,2))*((1-nu(B,p)*q)/powl(1-q,2));return num/den;}
int main(int argc,char**argv){long long k1=atoll(argv[1]),k2=atoll(argv[2]),N=atoll(argv[3]);long long d=k1-k2;
 long long P=N+llabs(k1)+llabs(k2)+2; vector<bool> comp(P+1,false); vector<double> r(2*N+1,1.0); ld logC=0;
 for(long long p=2;p<=P;p++){ if(comp[p])continue; if(p*p<=P) for(long long j=p*p;j<=P;j+=p) comp[j]=true;
  set<long long> col; for(long long c:{0LL,d,k1,-k2}) col.insert(((c%p)+p)%p);
  if(p<=7){vector<double>t(p);for(long long x=0;x<p;x++)t[x]=(double)rp(k1,k2,x,p);
    for(long long h=-N;h<=N;h++) r[h+N]*=t[((h%p)+p)%p]; continue;}
  long long g=0; while(col.count(g)) g++; ld rg=rp(k1,k2,g,p); logC+=logl(rg);
  for(long long c:col){ ld ratio=rp(k1,k2,c,p)/rg; if(fabsl(ratio-1)<1e-18)continue; double rr=(double)ratio;
   for(long long h=-N+(((c+N)%p)+p)%p; h<=N; h+=p) r[h+N]*=rr; } }
 {ld lp=logl((ld)P); logC+=-4.0L/((ld)P*lp)*(1-1/lp+2/(lp*lp));}
 ld C=expl(logC);
 // prefix over m=|h|: g(m) = sum_{h=±m, h not excluded} (C r -1)
 vector<ld> Hs; for(int i=0;i<=400;i++){ ld H=floorl(1e6L*powl((ld)N/1e6L,(ld)i/400)); Hs.push_back(H);} 
 ld S1=0,S2=0; size_t idx=0; printf("H,F\n");
 for(long long m=1;m<N && idx<Hs.size();m++){
   while(idx<Hs.size() && Hs[idx]<=m){ ld H=Hs[idx]; printf("%.0Lf,%.12Lf\n",H,S1-S2/H); idx++; }
   ld gm=0; for(long long h: {m,-m}){ if(h==d||h==k1||h==-k2) continue; gm+=C*(ld)r[h+N]-1; }
   S1+=gm; S2+=(ld)m*gm; }
}

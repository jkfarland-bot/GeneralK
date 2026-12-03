// F_{k1,k2}(H) = sum_{0<|h|<H, h not in {0,d,k1,-k2}} (1-|h|/H)(rho(h)-1),
// rho(h) = S({0,k1,h,h+k2}) / (S({0,k1}) S({0,k2})), exact local factors, sieved.
#include <bits/stdc++.h>
using namespace std;
typedef long double ld;
static int nu(const vector<long long>& S, long long p){ set<long long> s; for(auto x:S) s.insert(((x%p)+p)%p); return s.size(); }
static ld rp(long long k1,long long k2,long long x,long long p){ // local factor of rho at h = x mod p
  vector<long long> S={0,k1,x,x+k2}, A={0,k1}, B={0,k2};
  ld q=1.0L/p, num=(1-nu(S,p)*q)/powl(1-q,4), den=((1-nu(A,p)*q)/powl(1-q,2))*((1-nu(B,p)*q)/powl(1-q,2));
  return num/den; }
int main(int argc,char**argv){
  long long k1=atoll(argv[1]),k2=atoll(argv[2]); long long N=atoll(argv[3]);
  long long d=k1-k2; long long P=N+llabs(k1)+llabs(k2)+2;
  vector<char> comp(P+1,0); vector<double> r(2*N+1,1.0); // index h+N, h in [-N,N]
  ld logC=0;
  for(long long p=2;p<=P;p++){ if(comp[p]) continue; if(p*p<=P) for(long long j=p*p;j<=P;j+=p) comp[j]=1;
    // generic residue: find a residue not in the collision set
    set<long long> col; for(long long c: {0LL,d,k1,-k2}) col.insert(((c%p)+p)%p);
    if(p<=7){ // small primes: full table
      vector<ld> t(p); for(long long x=0;x<p;x++) t[x]=rp(k1,k2,x,p);
      for(long long h=-N;h<=N;h++) r[h+N]*=(double)t[((h%p)+p)%p];
      continue; }
    long long g=0; while(col.count(g)) g++;
    ld rg=rp(k1,k2,g,p); logC+=logl(rg);
    for(long long c: col){ ld ratio=rp(k1,k2,c,p)/rg; if(fabsl(ratio-1)<1e-18) continue;
      long long s=((( -N - c)%p)+p)%p; // first h>=-N with h ≡ c
      for(long long h=-N+((c - (-N))%p+p)%p; h<=N; h+=p) r[h+N]*=(double)ratio; }
  }
  // tail of generic product beyond P: prod p(p-4)/(p-2)^2 ~ exp(-sum 4/p^2) ~ exp(-4/(P log P))
  { ld lp=logl((ld)P); logC+=-4.0L/((ld)P*lp)*(1-1/lp+2/(lp*lp)); }
  ld C=expl(logC);
  if(argc>4){ for(long long h: {8LL,14LL,-10LL,20LL,26LL}) cout<<h<<" "<<setprecision(12)<<C*(ld)r[h+N]<<"\n"; }
  vector<long long> hs={1000,3000,10000,30000,100000,300000,1000000,2000000,3000000,5000000,7000000,10000000};
  cout<<"k1,k2,H,F\n";
  for(long long H:hs){ if(H>N) break; ld s=0;
    for(long long h=-(H-1);h<=H-1;h++){ if(h==0||h==d||h==k1||h==-k2) continue; s+=(1-(ld)llabs(h)/H)*(C*(ld)r[h+N]-1); }
    cout<<k1<<","<<k2<<","<<H<<","<<setprecision(12)<<s<<"\n"; }
}

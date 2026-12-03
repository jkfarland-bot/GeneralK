# F_k(H) for k large relative to H (Goldbach regime k = N >= H). Exact rho_k(h) via local factors.
import math,sys,numpy as np
def spf_sieve(n):
    s=np.zeros(n+1,dtype=np.int64)
    for i in range(2,int(n**.5)+1):
        if s[i]==0:
            blk=s[i*i::i]; blk[blk==0]=i; s[i*i::i]=blk
    z=np.where(s==0)[0]; s[z]=z; return s
def primes_of(n,spf):
    out=set(); n=abs(n)
    while n>1: p=int(spf[n]); out.add(p); n//=p
    return out
# generic constant G = prod_{p>=5} p(p-4)/(p-2)^2
P=np.arange(5,2_000_000); 
ps=spf_sieve(2_000_000); pr=[p for p in range(5,2_000_000) if ps[p]==p]
G=math.exp(sum(math.log(p*(p-4)/(p-2)**2) for p in pr)); G*=math.exp(4/(2e6*math.log(2e6)))  # tail
def nu(S,p): return len({x%p for x in S})
def fac(S,S2,p): return (1-nu(S,p)/p)/(1-1/p)**len(S)/((1-nu(S2,p)/p)/(1-1/p)**2)**2
def rho(k,h,spf):
    S=[0,k,h,h+k]; S2=[0,k]
    r=G*fac(S,S2,2)*fac(S,S2,3)
    for p in primes_of(k,spf)|primes_of(h,spf)|primes_of(h+k,spf)|primes_of(h-k,spf):
        if p>=5: r*=fac(S,S2,p)/(p*(p-4)/(p-2)**2)
    return r
def Sk(k,spf):
    s=2*0.6601618158468696
    for p in primes_of(k,spf):
        if p>2: s*=(p-1)/(p-2)
    return s
def Astar(k,spf): return sum(math.log(p)/(p-1) for p in primes_of(k,spf) if p>2)
if __name__=='__main__':
    k=int(sys.argv[1]); Hmax=int(sys.argv[2])
    spf=spf_sieve(k+Hmax+10)
    hs=np.arange(1,Hmax); g=np.array([rho(k,h,spf)+rho(k,-h,spf)-2 if h!=k else 0.0 for h in hs])
    G1=np.cumsum(g); G2=np.cumsum(hs*g); S=Sk(k,spf); A=Astar(k,spf)
    b0=2*0.5772156649+math.log(4*math.pi)-1
    for e in range(8,int(8*math.log10(Hmax))+1):
        H=int(10**(e/8)); F=G1[H-2]-G2[H-2]/H; L=math.log(H)
        print(f"{k},{H},{S*F:.5f},{-0.5*L*L-(b0+A)*L:.5f},{-0.5*L*L-b0*L:.5f}")

# F_{k1,k2}(H) = sum_{0<|h|<H, h not in {d,k1,-k2}} (1-|h|/H)(rho(h)-1), rho = S({0,k1,h,h+k2})/(S(k1)S(k2))
import sys, math, numpy as np
sys.path.insert(0,'/mnt/project-files/v9_run/side/broad')
import fk_bigk as B
def fac(S,A,Bs,p): return (1-B.nu(S,p)/p)/(1-1/p)**4/(((1-B.nu(A,p)/p)/(1-1/p)**2)*((1-B.nu(Bs,p)/p)/(1-1/p)**2))
def rho(k1,k2,h,spf):
    S=[0,k1,h,h+k2]; A=[0,k1]; Bs=[0,k2]
    r=B.G*fac(S,A,Bs,2)*fac(S,A,Bs,3)
    ps=set()
    for x in (k1,k2,h,h-k1,h+k2,h-k1+k2):
        if x: ps|=B.primes_of(x,spf)
    for p in ps:
        if p>=5: r*=fac(S,A,Bs,p)/(p*(p-4)/(p-2)**2)
    return r
if __name__=='__main__':
    k1,k2,Hmax=map(int,sys.argv[1:4]); d=k1-k2
    spf=B.spf_sieve(abs(k1)+abs(k2)+Hmax+10)
    hs=np.arange(-Hmax+1,Hmax); ex={0,d,k1,-k2}
    g=np.array([0.0 if h in ex else rho(k1,k2,int(h),spf)-1 for h in hs])
    for e in range(12,int(8*math.log10(Hmax))+1):
        H=int(10**(e/8)); m=np.abs(hs)<H
        F=float(np.sum((1-np.abs(hs[m])/H)*g[m])); print(k1,k2,H,round(F,5),round(math.log(H),4))

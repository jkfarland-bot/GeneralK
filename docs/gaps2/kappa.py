# predicted log H coefficient alpha = sum over degenerate points c in {0,d,k1,-k2} of kappa_c, kappa_c = prod_p (1-1/p) r_p(c)
import sys, mpmath as mp
from sympy import primefactors, primerange
mp.mp.dps=30
def nu(S,p): return len({x%p for x in S})
def rp(k1,k2,x,p):
    q=mp.mpf(1)/p
    return ((1-nu([0,k1,x,x+k2],p)*q)/(1-q)**4)/(((1-nu([0,k1],p)*q)/(1-q)**2)*((1-nu([0,k2],p)*q)/(1-q)**2))
# generic product prod_{p>=5} (p-1)(p-3)/(p-2)^2 via prime zeta
small=list(primerange(2,200))
def tail(k): return mp.primezeta(k)-sum(mp.mpf(p)**(-k) for p in small)
def logprod(coeff):
    direct=sum(sum(v*mp.log1p(-mp.mpf(a)/p) for a,v in coeff) for p in small if p>=5)
    return direct-sum(sum(v*mp.mpf(a)**k for a,v in coeff)*tail(k)/k for k in range(2,60))
GEN=mp.exp(logprod([(1,1),(3,1),(2,-2)]))
def kappa(k1,k2,c):
    spec=set(primefactors(abs(k1*k2*(k1-k2)*(k1+k2))))|{2,3}
    val=GEN
    for p in spec:
        val*=(1-mp.mpf(1)/p)*rp(k1,k2,c,p)
        if p>=5: val/=mp.mpf((p-1)*(p-3))/(p-2)**2
    return val
def alpha(k1,k2):
    d=k1-k2; pts=sorted({0,d,k1,-k2})
    ks={c:kappa(k1,k2,c) for c in pts}
    return sum(ks.values()), ks
if __name__=='__main__':
    for a in sys.argv[1:]:
        k1,k2=map(int,a.split(',')); A,ks=alpha(k1,k2); print(k1,k2,'alpha',mp.nstr(A,12),{c:mp.nstr(v,8) for c,v in ks.items()})

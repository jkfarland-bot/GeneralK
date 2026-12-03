# Phase 1: predicted beta_k (lattice units) for every even k, incl. 3 | k (L = 2)
import mpmath as mp, sys
from sympy import primefactors, primerange
mp.mp.dps=30
PR=[mp.mpf(p) for p in primerange(5,2*10**6)]
def psum(f, excl=()):
    s=mp.fsum(f(p) for p in PR if int(p) not in excl)
    return s+mp.quad(lambda x: f(x)/mp.log(x), [PR[-1], mp.inf])
g=mp.euler; g1=mp.stieltjes(1)
I0=1-mp.log(2*mp.pi); I1=mp.diff(mp.zeta,0,2)+mp.log(2*mp.pi)-1
S2=mp.mpf('1.32032363169373914785562422003')
def beta(k):
    P=[p for p in primefactors(k) if p>2]; L=2 if k%3==0 else 6
    ex=tuple(P)
    Sk=S2*mp.fprod([mp.mpf(p-1)/(p-2) for p in P]); c=1/(L*Sk)
    Ast=mp.fsum(mp.log(p)/(p-1) for p in P)
    ell=(mp.log(12) if L==6 else 2*mp.log(2))+Ast
    L2=-4*mp.log(2)**2-(mp.mpf(1.5)*mp.log(3)**2 if L==6 else 0)-psum(lambda p:6*mp.log(p)**2/(p-1)**2,ex)-mp.fsum((p+2)*mp.log(p)**2/mp.mpf(p-1)**2 for p in P)
    bz=g**2-2*g1+2*g*ell+(ell**2+L2)/2
    model=c*(I1+(2*g+ell)*I0-bz)
    gen=mp.exp(psum(lambda p: mp.log1p(-1/(p-2)**2),ex))
    if L==6:
        W0=gen/3
        return 1+model-W0*mp.log(3), dict(model=model,sector=-W0*mp.log(3))
    W0=gen/2
    A=mp.exp(psum(lambda p: mp.log(p*(p-4)/(p-2)**2),ex))*mp.fprod([mp.mpf(p*(p-2))/(p-1)**2 for p in P])
    sumu=mp.fprod([1+mp.mpf(1)/(p-2) for p in P])
    T=4*W0*Sk
    Evp=psum(lambda p:-2*mp.log(p)/((p-1)*(p-3)),ex)+mp.log(2)+Ast   # E_v'/E_v(0)
    # sum over a_k | rad k (odd part) of u'(a_k) log a_k = sumu * sum_p log p * (1/(p-2))/(1+1/(p-2))
    ulog=sumu*mp.fsum(mp.log(p)/(p-1) for p in P)
    Dg=-2*A*(W0/(A*sumu))*(sumu*(g+mp.log(2*mp.pi)-1+Evp)-ulog)   # A*E_v(0)*... with E_v(0)=W0/(A*sumu)
    sector=-6*W0*psum(lambda p: mp.log(p)/((p-1)*(p-3)),ex)
    diag=mp.mpf(2)  # 2w(k/2)(1 - A sum u') + 2 A sum u' (b=1 term of the Mellin sum) = 2
    return 1+diag+model+Dg+sector, dict(T=T,diag=diag,model=model,Dg=Dg,sector=sector)
for k in map(int,sys.argv[1:]):
    b,parts=beta(k); print(k, mp.nstr(b,10), {a:mp.nstr(v,8) for a,v in parts.items()})

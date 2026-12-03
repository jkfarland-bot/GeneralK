# predicted constant beta_{k1,k2} for F_{k1,k2}(H) = -alpha log H + beta + o(1)
# rule: on-lattice degenerate points c give Mellin constants P_c; every other configuration with bounded
# residual modulus n' contributes density * (-Lambda(n')/phi(n')); plus |E| from the subtracted points.
import sys, mpmath as mp
from sympy import primefactors, primerange, isprime
mp.mp.dps=25
def nu(S,p): return len({x%p for x in S})
def rp(k1,k2,x,p):
    q=mp.mpf(1)/p
    return ((1-nu([0,k1,x,x+k2],p)*q)/(1-q)**4)/(((1-nu([0,k1],p)*q)/(1-q)**2)*((1-nu([0,k2],p)*q)/(1-q)**2))
PR=list(primerange(5,300000))
def gen(p): return mp.mpf(p*(p-4))/(p-2)**2
def tailsum(f):  # sum over p > PR[-1] of f(p) ~ integral f(x)/log x
    return mp.quad(lambda x: f(x)/mp.log(x),[PR[-1],mp.inf])
def beta(k1,k2):
    d=k1-k2; E=sorted({0,d,k1,-k2})
    spec=set(primefactors(abs(k1*k2*d*(k1+k2))))
    # C = prod_{p>=5} r_p^gen
    logC=mp.mpf(0)
    rg={}
    for p in PR:
        if p in spec:
            col={c%p for c in E}; g=next(x for x in range(p) if x not in col); rg[p]=rp(k1,k2,g,p); logC+=mp.log(rg[p])
        else: logC+=mp.log(gen(p))
    logC+=tailsum(lambda x: -4/x**2)
    C=mp.e**logC
    K={l: rp(k1,k2,l,2)*rp(k1,k2,l,3) for l in range(6)}
    lat=[l for l in range(6) if K[l]!=0]
    def vc(c,p): return (rp(k1,k2,c,p)/rg[p]-1) if p in spec else mp.mpf(1)/(p-4)
    out={}; beta=mp.mpf(len(E)); alpha=0
    for c in E:
        # E_c(0) and log-derivative
        logE=mp.log(mp.mpf(1)/2)+mp.log(mp.mpf(2)/3); dE=mp.log(2)+mp.log(3)/2
        for p in PR:
            v=vc(c,p); logE+=mp.log((1+v)*(1-mp.mpf(1)/p)); dE+=-v*mp.log(p)/(1+v)+mp.log(p)/(p-1)
        logE+=tailsum(lambda x: 3/x**2)
        dE+=tailsum(lambda x: -2*mp.log(x)/((x-1)*(x-3)))
        Ec=mp.e**logE
        term=mp.mpf(0)
        on=K[c%6]!=0
        if on:
            kap=C*K[c%6]*Ec; alpha+=kap
            term+=-kap*(-mp.log(6)+mp.euler+mp.log(2*mp.pi)-1+dE)
            # term3: one extra prime p, residue x != c mod p
            t3=mp.mpf(0)
            for p in PR:
                col={e%p for e in E}-{c%p}
                if not col: continue
                vsum=mp.fsum((rp(k1,k2,x,p)/rg[p]-1) if p in spec else mp.mpf(1)/(p-4) for x in col)
                t3+=vsum/(1+vc(c,p))*(-mp.log(p)/(p-1))
            t3+=tailsum(lambda x: -3*mp.log(x)/((x-3)*(x-1)))
            term+=kap*t3
        # term2: lattice residues l != c mod 6 with n' = 6/gcd(l-c,6) prime
        for l in lat:
            if (l-c)%6==0: continue
            from math import gcd
            n=6//gcd((l-c)%6,6)
            if isprime(n): term+=C*K[l]*Ec*(-mp.log(n)/(n-1))
        out[c]=term; beta+=term
    return alpha,beta,out
if __name__=='__main__':
    for a in sys.argv[1:]:
        k1,k2=map(int,a.split(',')); A,b,o=beta(k1,k2)
        print(k1,k2,'alpha',mp.nstr(A,8),'beta',mp.nstr(b,8),{c:mp.nstr(v,6) for c,v in o.items()})

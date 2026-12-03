# F_N(H) for N up to ~1e13 (h << N), factoring h, h+-N with sympy.
import math,sys,numpy as np
from sympy import factorint
sys.path.insert(0,"/mnt/project-files/v9_run/side/broad"); import fk_bigk as B
spf=B.spf_sieve(300000)
def pf(n):
    n=abs(n)
    if n<len(spf): return B.primes_of(n,spf)
    return set(factorint(n).keys())
def rho(k,h,pk):
    S=[0,k,h,h+k]; S2=[0,k]
    r=B.G*B.fac(S,S2,2)*B.fac(S,S2,3)
    for p in pk|pf(h)|pf(h+k)|pf(h-k):
        if p>=5: r*=B.fac(S,S2,p)/(p*(p-4)/(p-2)**2)
    return r
k=int(sys.argv[1]); Hmax=int(sys.argv[2]); pk=pf(k)
S=2*0.6601618158468696
for p in pk:
    if p>2: S*=(p-1)/(p-2)
A=sum(math.log(p)/(p-1) for p in pk if p>2); b0=2*0.5772156649+math.log(4*math.pi)-1
hs=np.arange(1,Hmax); g=np.array([rho(k,h,pk)+rho(k,-h,pk)-2 for h in hs])
G1=np.cumsum(g); G2=np.cumsum(hs*g)
for e in range(8,int(8*math.log10(Hmax))+1):
    H=int(10**(e/8)); F=G1[H-2]-G2[H-2]/H; L=math.log(H)
    print(f"{k},{H},{S*F:.5f},{-0.5*L*L-(b0+A)*L:.5f},{-0.5*L*L-b0*L:.5f}")

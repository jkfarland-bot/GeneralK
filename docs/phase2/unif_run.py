import sys, math, numpy as np, mpmath as mp
K=int(sys.argv[1]); Hmax=int(sys.argv[2])
sys.argv=['x']
sys.path.insert(0,'/mnt/project-files/v9_run/side/broad')
import fk_bigk as B
exec(open('/mnt/project-files/v9_run/side/phase1/beta2.py').read().split('for k in map')[0])
from sympy import primefactors
k=K; P=[p for p in primefactors(k) if p>2]; L=2 if k%3==0 else 6
bl,parts=beta(k); Sk=float(S2*mp.fprod([mp.mpf(p-1)/(p-2) for p in P])); T=float(parts.get('T',0))
Ast=sum(math.log(p)/(p-1) for p in P); bk=2*0.5772156649015329+math.log(4*math.pi)-1+Ast
bh=Sk*(L*float(bl)-3)+(bk+T)*math.log(L)+0.5*math.log(L)**2
spf=B.spf_sieve(k+Hmax+10)
hs=np.arange(1,Hmax); g=np.array([0.0 if h==k else B.rho(k,h,spf)+B.rho(k,-h,spf)-2 for h in hs])
G1=np.cumsum(g); G2=np.cumsum(hs*g); S=B.Sk(k,spf)
print(f"k={k} L={L} S={S:.6f} (check {Sk:.6f}) T={T:.5f} beta_h_pred={bh:.5f}")
for H in [int(Hmax/16),int(Hmax/8),int(Hmax/4),int(Hmax/2),Hmax-1]:
    F=G1[H-2]-G2[H-2]/H; l=math.log(H)
    print(H, f"k/H={k/H:.4f}", f"resid={S*F+T*l+0.5*l*l+bk*l-bh:+.5f}")

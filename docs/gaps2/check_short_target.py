# Numerical check of the short-target Goldbach correlation (paper, Theorem "short target intervals").
# Compares sum_{N in I} R_X(N) R_X(N+d) with C(d) sum_{N in I} T_X(N) T_X(N+d) at X = 2*10^5.
import numpy as np, math
X=200000
# von Mangoldt
lam=np.zeros(X+1)
s=np.ones(X+1,bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
ps=np.nonzero(s)[0]
for p in ps:
    q=p; lp=math.log(p)
    while q<=X: lam[q]=lp; q*=p
f=lam.copy(); f[0]=0
n=1<<int(np.ceil(np.log2(2*X+2)))
F=np.fft.rfft(f,n); R=np.fft.irfft(F*F,n)[:2*X+1]; R=np.rint(R*1e0)/1e0
N=np.arange(2*X+1); T=np.maximum(0,np.minimum(N-1,2*X+1-N))
def C(d):
    if d%2: return 0.0
    v=2.0
    for p in map(float,ps[1:]):
        if p>100000: break
        v*=1+((p if d%int(p)==0 else 0)-1)/(p-1)**4
    return v
for d in [0,2,6,30,210,1000]:
  for (a,b) in [(int(0.5*X),int(0.5*X)+X//20),(int(1.0*X),int(1.0*X)+X//50),(2,2*X-d)]:
    I=np.arange(a,b)
    lhs=(R[I]*R[I+d]).sum(); rhs=C(d)*(T[I]*T[I+d]).sum()
    print(d,a,b-a,round(lhs/rhs,4))

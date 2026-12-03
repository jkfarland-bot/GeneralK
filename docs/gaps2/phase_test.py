# exact test of the phase lemma: for pairwise coprime moduli y_j with roots c_j, R = CRT root mod q = prod y_j.
# Claim: R/q = C*xbar/m + c_x/q (mod 1), m = q/x, xbar = x^-1 mod m, with C = sum_j (c_j - c_x) * ((m/y_j)^-1 mod y_j) * (m/y_j)  (mod m)
import random, math
from sympy import randprime
def crt(res):
    q=1
    for y,_ in res: q*=y
    R=0
    for y,c in res:
        M=q//y; R+=c*M*pow(M,-1,y)
    return R%q, q
bad=0
for trial in range(3000):
    ps=random.sample(range(5,400),0)
    ys=[]
    while len(ys)<4:
        y=1
        for _ in range(random.randint(1,2)):
            y*=randprime(5,300)
        if all(math.gcd(y,z)==1 for z in ys) and y not in ys and all(math.gcd(y,6)==1 for _ in [0]): ys.append(y)
    cs=[random.randint(-50,50) for _ in ys]
    R,q=crt(list(zip(ys,cs)))
    ix=random.randrange(4); x=ys[ix]; cx=cs[ix]; m=q//x; xbar=pow(x,-1,m)
    C=0
    for j,(y,c) in enumerate(zip(ys,cs)):
        if j==ix: continue
        Mj=m//y; C+=(c-cx)*Mj*pow(Mj,-1,y)
    C%=m
    from fractions import Fraction as Fr
    lhs=Fr(R,q)%1; rhs=(Fr(C*xbar,m)+Fr(cx,q))%1
    if lhs!=rhs: bad+=1
print('mismatches',bad,'of 3000')

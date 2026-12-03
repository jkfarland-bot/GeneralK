import sys,math,numpy as np,subprocess
for k in sys.argv[2].split(','):
    out=subprocess.run(['python3','-I',sys.argv[3] if len(sys.argv)>3 else 'fk_bigk.py',k,sys.argv[1]],capture_output=True,text=True).stdout.split()
    rows=[list(map(float,r.split(','))) for r in out]
    rows=[r for r in rows if r[1]>=300]
    L=np.array([math.log(r[1]) for r in rows]); d1=np.array([r[2]-r[3] for r in rows]); d0=np.array([r[2]-r[4] for r in rows])
    X=np.c_[L,np.ones_like(L)]
    c1=np.linalg.lstsq(X,d1,rcond=None)[0]; c0=np.linalg.lstsq(X,d0,rcond=None)[0]
    print(f"k={k}: resid slope vs T* {c1[0]:+.3f} (const {c1[1]:+.2f}); vs A*=0 law {c0[0]:+.3f}",flush=True)

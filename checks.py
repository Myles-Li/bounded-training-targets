"""Independent direct permutation and exact rational checks. No training."""
import os
for name in ("MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[name]="1"
from math import comb,log,sqrt
from itertools import combinations,permutations
from fractions import Fraction as F
import numpy as np

def words(n):
    return np.array([[2*int(i in a)-1 for i in range(n)] for a in combinations(range(n),n//2)])
def e(m,k,t):
    c=comb(m,t)
    return F(sum((-1)**j*comb(k,j)*comb(m-k,t-j)**2
                 for j in range(min(k,t)+1)),c*c)

def spectrum():
    tests=0
    for m in range(2,101):
        for t in range(m+1):
            r=F(m-2*t,m)
            bound=r*r+(1-r*r)/(2*m-2)
            for k in range(2,m+1):
                z=e(m,k,t)
                assert abs(z)<=bound
                if k==2:assert z==2*r*r-bound
                tests+=1
    print("Exact higher eigenvalues:",tests)

def reads():
    checked=0
    for n in range(6,82,2):
        m=n//2
        for r in range(1,n):
            l=n-r
            average=0
            for b in range(max(0,m-l),min(m,r)+1):
                # Number of plus signs in the unread part is m-b.
                u=m-b
                z=F(r*l+(2*b-r)**2,l*n)
                if l>1:assert (1-z)/(l-1)<=z
                if r>=3 and l>1:
                    row=z*z+(1-z)**2/(l-1)
                    assert row+(1-row)/(n-2)<=z
                mass=F(comb(l,u),comb(n,m))
                if r<3:
                    for k in range(2,m+1):
                        d=comb(n,k)-comb(n,k-1)
                        assert F(1,2*d*mass)<=z
                average+=z*mass*comb(r,b)
                checked+=1
            assert average==F(r,n-1)
    print("Cylinder types:",checked)

def raw(n):
    X=words(n)
    N=len(X)
    lookup={tuple(x):i for i,x in enumerate(X)}
    perms=list(permutations(range(n)))
    out=np.array([[lookup[tuple(x[p,])] for x in X] for p in perms])
    Z=np.eye(N)[out]-1/N
    # All raw row transcripts up to symmetry, plus arbitrary cells and extreme sizes.
    groups=set()
    for r in range(n):
        for x in X:
            groups.add(tuple(np.flatnonzero(np.all(X[:,:r]==x[:r],axis=1))))
    rng=np.random.default_rng(n)
    if n==4:
        for s in range(1,N+1):groups.update(combinations(range(N),s))
    else:
        for s in range(1,N+1):
            for _ in range(4):groups.add(tuple(sorted(rng.choice(N,s,replace=False))))
    # Conditional covariance from the definition vs Johnson projection blocks.
    t=(n-X@X.T)//4
    m=n//2
    K=np.array([[float(e(m,k,d)) for d in range(m+1)] for k in range(1,m+1)])[:,t]
    maxerr=0.
    for A in sorted(groups):
        s=len(A)
        mat=Z[:,A,:].reshape(len(perms),s*N)
        cov=mat.T@mat*N/(len(perms)*s)
        direct=np.linalg.eigvalsh(cov)[-1]
        levels=np.linalg.eigvalsh(K[:,A,:][:,:,A]/s)[:,-1]
        maxerr=max(maxerr,abs(direct-levels.max()))
        assert direct<=levels[0]+(1-levels[0])/(n-2)+1e-10
        if s==N-1:assert abs((1+s*direct)/N-(2/3 if n==4 else .25))<1e-10
    assert maxerr<1e-10
    print("Direct kernel check:",n,len(groups),"max error %.2g"%maxerr)
    # Compute the original squared gain for a label, averaging rules last.
    def gain(C,T):
        assert (np.sum(T*T,axis=-1)<=1+1e-10).all()
        val=0
        for c in set(C):
            h=T[:,[v==c for v in C],:]
            a=h.mean(1)
            val+=h.shape[1]/N*np.mean(np.sum((a-a.mean(0))**2,axis=1))
        return val
    Y=X[out]
    for r in range(1,n):
        score=gain([tuple(x[:r]) for x in X],Y/sqrt(n))
        rel=gain([tuple(x[0]*x[1:r]) for x in X],X[None,:,0,None]*Y/sqrt(n))
        assert abs(score-rel)<1e-10 and abs(score-r/(n-1))<1e-10
    if n==4:
        V=(3*np.eye(3)-1)/sqrt(6)
        ids=np.minimum(np.arange(N),N-1-np.arange(N))
        U=V[ids]
        score=gain([0]*N,(U[None,:,:,None]*U[out][:,:,None,:]).reshape(len(out),N,9))
        one=gain(list(ids==0),U[out]*np.where(ids==1,-1.,1.)[None,:,None])
        assert abs(score-.5)<1e-10 and abs(one-5/6)<1e-10
        print("Four rows:",score,one)
    else:
        # Representatives contain row 0. Pair their other two indices into incident edges.
        groups=[(0,1),(2,3)]+[(j,) for j in range(4,10)]
        assert all(X[i]@X[j]==2 for i,j in groups[:2])
        label={k:i for i,G in enumerate(groups) for k in G}
        a=gain([label[min(i,N-1-i)] for i in range(N)],Y*X[None,:,0,None]/sqrt(n))
        assert abs(a-13/15)<1e-10
        print("Six rows, three bits:",a)
        # For Q6(2), sum over subsets in chunks using two independent half tables.
        W=(np.arange(1024)[:,None]>>np.arange(10))&1
        tops=np.zeros(21,dtype=int)
        for mask in W:
            totals=mask@X[:10]+W@X[10:]
            np.maximum.at(tops,mask.sum()+W.sum(1),np.sum(totals**2,axis=1))
        assert np.all(tops<=12*np.arange(21))
        print("Six-row raw subset maxima:",tops.tolist())

def gradient():
    for n in [6,10,14]:
        X=words(n)
        p=np.arange(1,n+1,dtype=float)
        p/=p.sum()
        for i in [0,n-1]:
            Y=X[:,i]
            true=p-np.eye(n)[i]
            for b in [0.,.25,1.]:
                g=(1-b)*(p-1/n)+(n-1)/n*(b*(X@p)-Y)[:,None]*X
                assert np.max(np.abs(g.mean(0)-true))<1e-10
                empirical=((g-true)**2).sum(1).mean()
                expected=(n-2)*np.linalg.norm(b*(p-1/n)-(np.eye(n)[i]-1/n))**2
                assert abs(empirical-expected)<1e-10
    print("Gradient identities passed")

def center(n,b):
    lo,hi=0.,1.
    for _ in range(70):
        a=(lo+hi)/2
        if a==1:break
        f=n*((1+a)*log(1+a)+(1-a)*log(1-a))/2+log(1+sqrt(n)*a)
        if f<=b*log(2):lo=a
        else:hi=a
    return lo**2

if __name__=="__main__":
    raw(4)
    raw(6)
    reads()
    gradient()
    spectrum()
    for n in (100,1000,10000,100000):
        print(n, "center at b=n/10",round(center(n,n//10),7),
              "n*center at b=10",round(n*center(n,10),5))

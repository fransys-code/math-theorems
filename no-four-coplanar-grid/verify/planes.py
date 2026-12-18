# Exact maxima of the plane masses sigma for the 13 normals of height 1, and the bound M/2 for height >= 2.
# usage: planes.py <table file> [tau]   (exact rational arithmetic; block order irrelevant: all sites count in A_L)
import sys
from fractions import Fraction as Fr
def load(fn):
    a=list(map(int,open(fn).read().split())); k,den=a[0],a[1]; return k,den,a[2:2+k**3],a[2+k**3:2+2*k**3]
def planes(k,den,b):
    B=lambda c:b[(c[0]*k+c[1])*k+c[2]]; res={}
    R=range(k)
    for nu in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
        m=sum(map(abs,nu)); d={}                      # after reflection of the cells with nu_i=-1 the plane is sum_{nu_i!=0} x_i = t
        for i in R:
            for j in R:
                for l in R:
                    c=(i,j,l); s=sum((x if e==1 else k-1-x) for x,e in zip(c,nu) if e); d[s]=d.get(s,0)+B(c)
        g=lambda s:d.get(s,0); best=Fr(0)
        if m==1: best=Fr(max(d.values()))              # projected area of a cell section: 1 on the slab
        elif m==2: best=Fr(max(d.values()))            # density of U+V: tent, value at t=s+1 is d[s]; piecewise affine, max at integers
        else:                                          # density of U+V+W: quadratic pieces; t=n+x, x in [0,1]
            for n in range(0,3*k):
                p,q,r=g(n),g(n-1),g(n-2)               # p x^2/2 + q(1/2+x-x^2) + r (1-x)^2/2
                A=Fr(p+r,2)-q; Bc=Fr(q-r); C=Fr(q+r,2); cand=[Fr(0),Fr(1)]
                if A<0 and 0<-Bc/(2*A)<1: cand.append(-Bc/(2*A))
                best=max([best]+[A*x*x+Bc*x+C for x in cand])
        res[nu]=best/(den*k*k)
    M=max(sum(max(B(tuple({ax:x,(ax+1)%3:u,(ax+2)%3:w}[i] for i in range(3))) for x in R) for u in R for w in R) for ax in range(3))
    return res,Fr(M,den*k*k)
if __name__=='__main__':
    k,den,b,r=load(sys.argv[1]); res,M=planes(k,den,b); tau=float(sys.argv[2]) if len(sys.argv)>2 else 2.0; s=(2/tau)**(1/3)
    for nu,v in res.items(): print(nu,v,'= %.5f'%float(v))
    mx=max(max(res.values()),M/2); print('height>=2: at most M/2 =',M/2,'= %.5f'%float(M/2))
    print('max plane mass %.5f, after scaling by (2/%g)^(1/3)=%.5f: %.5f'%(float(mx),tau,s,float(mx)*s),'OK (<3)' if float(mx)*s<2.999 else 'NOT <3')

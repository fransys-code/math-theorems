# exact sup of sigma/h over all planes; sections computed as exact polygon areas by clipping (no convolution formula)
import sys
from fractions import Fraction as Fr
from itertools import product
a=list(map(int,open(sys.argv[1]).read().split())); k,den=a[0],a[1]; rho={c:a[2+(c[0]*k+c[1])*k+c[2]] for c in product(range(k),repeat=3)}
def clip(poly,f):   # keep f>=0, f affine
    out=[]
    for i in range(len(poly)):
        P,Q=poly[i],poly[(i+1)%len(poly)]; u,v=f(P),f(Q)
        if u>=0: out.append(P)
        if u*v<0: s=u/(u-v); out.append((P[0]+s*(Q[0]-P[0]),P[1]+s*(Q[1]-P[1])))
    return out
def area(p): return abs(sum(p[i][0]*p[(i+1)%len(p)][1]-p[(i+1)%len(p)][0]*p[i][1] for i in range(len(p))))/2 if len(p)>2 else Fr(0)
unit={}
def sec(nu,t):      # projected area (chart axis = first i with |nu_i|=1) of {nu.x=t} in unit cell [0,1]^3
    key=(nu,t)
    if key in unit: return unit[key]
    ax=next(i for i in range(3) if abs(nu[i])==1); u,w=(ax+1)%3,(ax+2)%3; s=nu[ax]
    sq=[(Fr(0),Fr(0)),(Fr(1),Fr(0)),(Fr(1),Fr(1)),(Fr(0),Fr(1))]
    x=lambda P:(t-nu[u]*P[0]-nu[w]*P[1])*s
    unit[key]=area(clip(clip(sq,x),lambda P:1-x(P))); return unit[key]
def sigma(nu,T): return sum((v*sec(nu,T-sum(n*c for n,c in zip(nu,cell))) for cell,v in rho.items() if v),Fr(0))/(den*k*k)
best=(Fr(0),None)
for nu in product((-1,0,1),repeat=3):
    if nu<=(0,0,0): continue
    if sum(map(abs,nu))==1:
        ax=[i for i in range(3) if nu[i]][0]; vals=[(Fr(sum(v for c,v in rho.items() if c[ax]==q),den*k*k),('layer',q)) for q in range(k)]
    else:
        lo=k*sum(min(0,x) for x in nu); hi=k*sum(max(0,x) for x in nu); vals=[]
        for n in range(lo,hi):   # on [n,n+1] sigma is a polynomial of degree <=2: interpolate exactly
            f0,f1,f2=(sigma(nu,Fr(n)+Fr(j,2)) for j in range(3)); A=2*f0-4*f1+2*f2; B=-3*f0+4*f1-f2
            q=sigma(nu,Fr(n)+Fr(1,3)); assert q==A/9+B/3+f0
            c=[(f0,Fr(n)),(f2,Fr(n+1))]
            if A<0 and 0<-B/(2*A)<1: x=-B/(2*A); c.append((A*x*x+B*x+f0,n+x))
            vals+=c
    m=max(vals,key=lambda z:z[0]); print(nu,m[0],'=%.6f'%m[0],'at',m[1]); best=max(best,(m[0],nu),key=lambda z:z[0])
M=max(Fr(sum(max(rho[tuple(x if i==ax else (p if i==(ax+1)%3 else q) for i in range(3))] for x in range(k)) for p in range(k) for q in range(k)),den*k*k) for ax in range(3))
print('h>=2: sigma/h <= M/2 =',M/2,'=%.6f'%(M/2)); P=max(best[0],M/2); print('P =',P,float(P))
mass=Fr(sum(rho.values()),den*k**3); print('mass M =',mass,float(mass))
for tau in sys.argv[2:]:
    tau=Fr(tau); # c = M (2/tau)^(1/3); exact checks of cubes
    c3=mass**3*2/tau; n=int(round(float(c3)**(1/3)*10**6)); 
    while Fr(n,10**6)**3>c3: n-=1
    while Fr(n+1,10**6)**3<=c3: n+=1
    print('tau',tau,'c in [%d,%d]e-6'%(n,n+1),' s*P<3:',P**3*2/tau<27,' (s P)=%.6f'%(float(P)*float(2/tau)**(1/3)))

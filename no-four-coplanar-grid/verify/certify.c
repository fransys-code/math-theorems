// Certified upper bound for T(p) = 1/(3 zeta(3)) * sum_{axes} int_{[-1,1]^2} sigma(p;a,b)^3 da db  (block order).
// Second-order (mean value) enclosures over boxes of points and patches of slopes; see ../PROOF.md, section 12.
// usage: certify <table file> <tau> [kappa=30] [maxdepth=45] [threads=4]
// table file: k den, then k^3 integers b (density b/den), then k^3 integers r (rank of the cell in the block order).
// A point of the closed cell Q sees the cells of rank <= rank(Q).  Exit status 0 iff T(p)<=tau is certified for
// every p in every cell with b>0.  The table must be invariant under permutations of the coordinates.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
#define KM 16
typedef double Den[KM][KM][KM];
static int k; static double H, tau, kappa=30; static int maxd=45, nth=4;
static long ib[KM][KM][KM], rk[KM][KM][KM]; static Den d;
static const double Z3LOW=1.2020569;             // lower bound for zeta(3)=1.20205690315...
#define SLOP 1e-9
static inline double mn(double x,double y){return x<y?x:y;}
static inline double mx(double x,double y){return x>y?x:y;}
static inline double Phi(double x){return x<=0?0:(x>=1?x-.5:.5*x*x);}
// P(A U + B V >= s) for U,V uniform on [0,1], A,B>0
static inline double frac(double A,double B,double s){
  if(B>A){double t=A;A=B;B=t;}
  if(s<=0)return 1; if(s>=A+B)return 0;
  double L=1-s/A, r=B/A, R=L+r;
  if(R<=1&&L>=0)return L+.5*r;
  if(R<=1)return .5*R*R/r;                        // L<0
  if(L>=0)return 1-.5*(1-L)*(1-L)/r;              // R>1
  return (R-.5)/r;                                // L<0, R>1 : cannot occur since r<=1 gives R-L<=1 (kept for safety)
}
typedef struct{double c[3],e[3];} Box;
typedef struct{double F,U,Gt,Rt,Ga,Ra,Gb,Rb;} Out;
// Jumps of the density across the planes x_ax = q/k, q=0..k, merged into rectangles of constant jump c:
// sigma = sum over rectangles of c * |{(y,z) in rectangle : x(y,z) >= q/k}|.
typedef struct{int q,i0,i1,j0,j1;double c;} Rect;
static Rect R[3][(KM+1)*KM*KM]; static int nR[3];
static void rects(void){
  for(int ax=0;ax<3;ax++){ int u=(ax+1)%3,w=(ax+2)%3; nR[ax]=0;
    for(int q=0;q<=k;q++){ double c[KM][KM]; for(int i=0;i<k;i++)for(int j=0;j<k;j++){int t[3];t[u]=i;t[w]=j;
        t[ax]=q; double x=q<k?d[t[0]][t[1]][t[2]]:0; t[ax]=q-1; double y=q>0?d[t[0]][t[1]][t[2]]:0; c[i][j]=x-y;}
      for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(c[i][j]!=0){ double v=c[i][j]; int j1=j,i1=i;
        while(j1<k&&c[i][j1]==v)j1++;
        for(;;){ int ok=i1<k; for(int t=j;t<j1&&ok;t++)ok=c[i1][t]==v; if(!ok)break; i1++; }
        for(int x=i;x<i1;x++)for(int y=j;y<j1;y++)c[x][y]=0;
        R[ax][nR[ax]++]=(Rect){q,i,i1,j,j1,v}; } } }
}
// chart ax: x = p_x + a(y-p_y) + b(z-p_z), patch half width hd (|a|>=hd, |b|>=hd)
// F = sigma at the centre, U = first order upper bound, G +- R = enclosures of the derivatives in (tau,alpha,beta)
static void sig(const Box*B,int ax,double a,double b,double hd,double tm,int second,Out*o){
  int u=(ax+1)%3,w=(ax+2)%3; double px=B->c[ax],pu=B->c[u],pw=B->c[w];
  double F=0,U=0,Gt=0,Rt=0,Ga=0,Ra=0,Gb=0,Rb=0, aa=fabs(a),ab=fabs(b);
  double a0=mx(0,aa-hd),a1=aa+hd,b0=mx(0,ab-hd),b1=ab+hd;
  for(int n=0;n<nR[ax];n++){ const Rect*r=&R[ax][n]; double wy=(r->i1-r->i0)*H, wz=(r->j1-r->j0)*H, c=r->c;
    double Y=(a>0?r->i0:r->i1)*H-pu, Z=(b>0?r->j0:r->j1)*H-pw;  // corner of the rectangle where x is smallest
    double s=r->q*H-(px+a*Y+b*Z), es=tm+hd*(fabs(Y)+fabs(Z))+SLOP, s0=s-es, s1=s+es, A1=a1*wy, C1=b1*wz, ar=wy*wz;
    if(s0>=A1+C1)continue;                                // never reached
    if(s1<=0){F+=c*ar;U+=c*ar;continue;}                  // always passed
    double A=aa*wy,C=ab*wz,A0=a0*wy,C0=b0*wz;
    F+=c*ar*frac(A,C,s);
    // first order bound: x lies between the affine functions with corner value -+es and slopes A0,C0 / A1,C1
    U+= c>0 ? c*ar*frac(A1,C1,s0) : c*ar*(A0>0&&C0>0?frac(A0,C0,s1):(A0+C0>0?mx(0,mn(1,1-s1/(A0+C0))):0));
    if(!second)continue;
    // enclosure of lambda = min(s,A,C,A+C-s)_+/(A C)
    double M0=mx(A0,C0), M1=mx(A1,C1), p0=mx(s0,0), hi1=1/M0;
    if(A0*C0>0)hi1=mn(hi1,s1/(A0*C0));
    if(A0>0)hi1=mn(hi1,mx(0,1-mx(0,s0-A1)/C1)/A0);
    if(C0>0)hi1=mn(hi1,mx(0,1-mx(0,s0-C1)/A1)/C0);
    if(hi1<=0)continue;
    double lo1=mn(1/M1,p0/(A1*C1)), t4=A0+C0-s1;
    if(t4<=0)lo1=0; else if(A0*C0>0)lo1=mn(lo1,t4/(A0*C0));
    // enclosures of the midpoint (um,vm) of the segment {AU+CV=s} in the unit square
    double ub=.5*((A0>0?mn(1,s1/A0):1)+(s1>C0?(A0>0?mn(1,(s1-C0)/A0):1):0)), ua=.5*(mn(1,p0/A1)+mn(1,mx(0,s0-C1)/A1));
    double vb=.5*((C0>0?mn(1,s1/C0):1)+(s1>A0?(C0>0?mn(1,(s1-A0)/C0):1):0)), va=.5*(mn(1,p0/C1)+mn(1,mx(0,s0-A1)/C1));
    double lm=.5*(lo1+hi1)*ar, lr=.5*(hi1-lo1)*ar, hh=hi1*ar, ac=fabs(c);
    double ym=Y+(a>0?wy:-wy)*.5*(ua+ub), yr=.5*wy*(ub-ua), zm=Z+(b>0?wz:-wz)*.5*(va+vb), zr=.5*wz*(vb-va);
    Gt+=c*lm; Rt+=ac*lr; Ga+=c*lm*ym; Ra+=ac*(lr*fabs(ym)+hh*yr); Gb+=c*lm*zm; Rb+=ac*(lr*fabs(zm)+hh*zr);
  }
  o->F=F;o->U=U;o->Gt=Gt;o->Rt=Rt;o->Ga=Ga;o->Ra=Ra;o->Gb=Gb;o->Rb=Rb;
}
typedef struct{double s,L[3];long n;} Acc;
static void patch(const Box*B,int ax,double a,double b,double hd,double tol,Acc*acc){
  int u=(ax+1)%3,w=(ax+2)%3; double aa=fabs(a),ab=fabs(b); Out o; acc->n++;
  double t0=B->e[ax]+aa*B->e[u]+ab*B->e[w], tm=t0+hd*(B->e[u]+B->e[w]);
  int sec = !(aa<hd*1.5&&ab<hd*1.5);                        // not one of the four patches touching (0,0)
  sig(B,ax,a,b,hd,tm,sec,&o);
  double ar=4*hd*hd, U=mx(0,o.U)+SLOP, v1=U*U*U, F=mx(0,o.F), ex=v1-F*F*F, v2=0,L=0; int use2=0;
  if(sec){ double r=tm*o.Rt+hd*(o.Ra+o.Rb)+SLOP, f=F+r, g=fabs(o.Gt), gt=g*t0;
    double ka=fabs(o.Ga)+g*B->e[u], kb=fabs(o.Gb)+g*B->e[w];
    v2=f*f*f+3*f*gt*gt+gt*gt*gt+(f+gt)*hd*hd*(ka*ka+kb*kb); L=3*f*f*o.Gt;
    if(v2<v1){use2=1; ex=v2-F*F*F;} }
  if(hd>1.0/4096 && ex*ar*(hd/(hd+t0))>tol){ double h=hd/2;
    for(int i=-1;i<2;i+=2)for(int j=-1;j<2;j+=2)patch(B,ax,a+i*h,b+j*h,h,tol,acc); return; }
  if(use2){acc->s+=ar*v2; acc->L[ax]+=ar*L; acc->L[u]-=ar*L*a; acc->L[w]-=ar*L*b;}
  else acc->s+=ar*v1;
}
static double Tup(const Box*B,double tol,long*cnt,double*gr){
  Acc c={0,{0,0,0},0}; for(int ax=0;ax<3;ax++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)
    patch(B,ax,-.75+.5*i,-.75+.5*j,.25,tol,&c);
  *cnt+=c.n; for(int i=0;i<3;i++){gr[i]=c.L[i];c.s+=fabs(c.L[i])*B->e[i];}
  return c.s/(3*Z3LOW)*(1+1e-6)+1e-5;       // rounding allowance, see the text
}
static long nbox[64],evals; static double peak; static int fail;
static void rec(Box B,int dep){
  if(fail)return; long c=0; double gr[3], em=mx(B.e[0],mx(B.e[1],B.e[2]));
  double t=Tup(&B,kappa*em*em*em,&c,gr);
  #pragma omp critical
  {nbox[dep]++; evals+=c; if(t<=tau&&t>peak)peak=t;}
  if(t<=tau)return;
  if(dep>=maxd){ if(!fail)printf("FAIL at %.6f %.6f %.6f T<=%.4f\n",B.c[0],B.c[1],B.c[2],t); fail=1; return;}
  int x=0; for(int i=1;i<3;i++)if(B.e[i]>B.e[x]*1.0001)x=i;
  Box C=B; C.e[x]/=2; C.c[x]=B.c[x]-C.e[x]; Box E=C; E.c[x]=B.c[x]+C.e[x];
  #pragma omp task firstprivate(C)
  rec(C,dep+1);
  #pragma omp task firstprivate(E)
  rec(E,dep+1);
}
#ifndef NOMAIN
int main(int c,char**v){
  if(c<3){puts("usage");return 2;} FILE*f=fopen(v[1],"r"); long den,sum=0; if(!f||fscanf(f,"%d %ld",&k,&den)!=2||k>KM)return 2; H=1.0/k;
  #define LOOP for(int i=0;i<k;i++)for(int j=0;j<k;j++)for(int l=0;l<k;l++)
  LOOP{if(fscanf(f,"%ld",&ib[i][j][l])!=1||ib[i][j][l]<0)return 2;sum+=ib[i][j][l];}
  LOOP if(fscanf(f,"%ld",&rk[i][j][l])!=1)return 2;
  tau=atof(v[2]); if(c>3)kappa=atof(v[3]); if(c>4)maxd=atoi(v[4]); if(c>5)nth=atoi(v[5]);
  LOOP if(ib[i][j][l]!=ib[j][i][l]||ib[i][j][l]!=ib[i][l][j]||rk[i][j][l]!=rk[j][i][l]||rk[i][j][l]!=rk[i][l][j]){puts("table not symmetric");return 2;}
  double t0=omp_get_wtime();
  for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int l=j;l<k;l++){ if(!ib[i][j][l])continue;
    for(int p=0;p<k;p++)for(int q=0;q<k;q++)for(int r=0;r<k;r++)d[p][q][r]=rk[p][q][r]<=rk[i][j][l]?(double)ib[p][q][r]/den:0;
    rects(); Box B={{(i+.5)*H,(j+.5)*H,(l+.5)*H},{H/2,H/2,H/2}}; long n0=evals; double p0=peak; peak=0;
    #pragma omp parallel num_threads(nth)
    #pragma omp single
    rec(B,0);
    if(getenv("VERB")){printf("cell %d %d %d max accepted %.5f evals %.3g time %.1f\n",i,j,l,peak,(double)(evals-n0),omp_get_wtime()-t0);fflush(stdout);}
    peak=mx(peak,p0); if(fail)return 1; }
  printf("boxes by depth:"); for(int i=0;i<64;i++)if(nbox[i])printf(" %d:%ld",i,nbox[i]);
  double mass=(double)sum/den/(k*k*k);
  printf("\nPASS T <= %s on the support (largest accepted bound %.6f); mass = %ld/(%ld*%d^3) = %.6f; mass*(2/tau)^(1/3) = %.6f; evals %ld, %.0f s\n",
    v[2],peak,sum,den,k,mass,mass*cbrt(2/tau),evals,omp_get_wtime()-t0);
  return 0;
}
#endif

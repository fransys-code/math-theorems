// Second verifier, written independently of certify.c: T_Q(p) <= tau for all p in closure of cells Q of positive density.
// Every floating operation is done with rounding mode UPWARD (set in every thread, never changed);
// lower bounds are obtained by negation.  Boxes, slopes, deltas, levels are dyadic => exact (asserted bit budget).
// usage: ver table tau [sym=1] [cellfilter i j l]   (deep recursion: raise the stack limit, see run.sh)
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <fenv.h>
#include <immintrin.h>
#include <omp.h>
#include <assert.h>
#pragma STDC FENV_ACCESS ON
typedef __m256d V;
#define MAXK 12
#define MAXR 128
static int K, scale, rho[MAXK][MAXK][MAXK], rnk[MAXK][MAXK][MAXK];
static double tau, DEN; static int SYM=1, NPASS=2;
static double THETA=1.6, DMINF=0.25, KAP=0.5, TD0=0.1, OM=0.5;
typedef struct { int n; double X[MAXR],Y[MAXR],Z[MAXR],wy[MAXR],wz[MAXR],c[MAXR],sg[MAXR]; double cst; } __attribute__((aligned(32))) RL;
typedef struct { int n; int q[MAXR],y0[MAXR],y1[MAXR],z0[MAXR],z1[MAXR],j[MAXR]; } RI; // integer rects
static inline V set(double x){return _mm256_set1_pd(x);}
static const double SGN=-0.0;
#define NEG(x) _mm256_xor_pd(x,set(SGN))
#define ADD _mm256_add_pd
#define SUB _mm256_sub_pd
#define MUL _mm256_mul_pd
#define DIV _mm256_div_pd
#define MAX _mm256_max_pd
#define MIN _mm256_min_pd
#define BL _mm256_blendv_pd   /* BL(a,b,m)= m?b:a */
#define LT(a,b) _mm256_cmp_pd(a,b,_CMP_LT_OQ)
#define LE(a,b) _mm256_cmp_pd(a,b,_CMP_LE_OQ)
#define GE(a,b) _mm256_cmp_pd(a,b,_CMP_GE_OQ)
// upper bound of sign*H(s,A,C), H = measure{(U,V) in [0,1]^2: AU+CV>=s}; s,A,C exact; sb = sign bit mask
static inline V Hs(V s,V A,V C,V sb){
  V M=MAX(A,C), m=MIN(A,C), T=ADD(A,C), r=SUB(T,s), one=_mm256_xor_pd(set(1.0),sb), zero=_mm256_setzero_pd();
  V AC2=MUL(ADD(A,A),C);
  V N1=MUL(_mm256_xor_pd(NEG(s),sb),s);
  V N2=_mm256_xor_pd(SUB(MUL(m,set(0.5)),s),sb);
  V N3=MUL(_mm256_xor_pd(r,sb),r);
  V lm=LT(s,m), lM=LT(s,M);
  V N=BL(BL(N3,N2,lM),N1,lm), D=BL(BL(AC2,M,lM),AC2,lm), k=BL(zero,one,lM);
  V v=ADD(DIV(N,D),k);
  v=BL(v,one,LE(s,zero));
  v=BL(v,zero,GE(s,T));
  return v;
}
static inline double hsum(V x){ double t[4]; _mm256_storeu_pd(t,x); return t[0]+t[1]+t[2]+t[3]; }
typedef struct { double U1,F,Gt,Ga,Gb,Rt,Ra,Rb; } EV;
static void eval(const RL*L,double a,double b,double d,double tm,int second,EV*o){
  V sU=_mm256_setzero_pd(),sF=sU,Pt=sU,Nt=sU,Pa=sU,Na=sU,Pb=sU,Nb=sU,zero=sU,one=set(1.0),half=set(0.5);
  V va=set(a),vb=set(b),vd=set(d),absm=set(SGN);
  V aa=_mm256_andnot_pd(absm,va),ab=_mm256_andnot_pd(absm,vb);
  V sga=_mm256_and_pd(va,absm),sgb=_mm256_and_pd(vb,absm), vtm=set(tm);
  for(int i=0;i<L->n;i+=4){
    V X=_mm256_load_pd(L->X+i),Y=_mm256_load_pd(L->Y+i),Z=_mm256_load_pd(L->Z+i),wy=_mm256_load_pd(L->wy+i),wz=_mm256_load_pd(L->wz+i);
    V c=_mm256_load_pd(L->c+i),sb=_mm256_load_pd(L->sg+i);
    V A=MUL(aa,wy),C=MUL(ab,wz),dA=MUL(vd,wy),dC=MUL(vd,wz);
    V s=SUB(SUB(X,MUL(va,Y)),MUL(vb,Z));
    V es=ADD(vtm,MUL(vd,ADD(_mm256_andnot_pd(absm,Y),_mm256_andnot_pd(absm,Z))));
    V s0=SUB(s,es),s1=ADD(s,es),A0=SUB(A,dA),A1=ADD(A,dA),C0=SUB(C,dC),C1=ADD(C,dC);
    V u=Hs(BL(s0,s1,sb),BL(A1,A0,sb),BL(C1,C0,sb),sb);
    sU=ADD(sU,MUL(c,u));
    sF=ADD(sF,MUL(c,Hs(s,A,C,sb)));
    if(!second) continue;
    V sp0=MAX(s0,zero), sp1=MAX(s1,zero);
    V h=DIV(one,MAX(A0,C0));
    h=MIN(DIV(sp1,MUL(A0,C0)),h);                                  // NaN in first arg -> second arg
    V n3=MAX(SUB(C1,MAX(SUB(s0,A1),zero)),zero), n4=MAX(SUB(A1,MAX(SUB(s0,C1),zero)),zero);
    h=MIN(DIV(n3,MUL(C1,A0)),h); h=MIN(DIV(n4,MUL(A1,C0)),h);
    V off=_mm256_or_pd(LE(s1,zero),GE(s0,ADD(A1,C1)));
    h=_mm256_andnot_pd(off,h);
    // minus lower bound
    V l=DIV(set(-1.0),MAX(A1,C1));
    l=MAX(l,DIV(NEG(sp0),MUL(A1,C1)));
    V nn=SUB(ADD(A0,C0),s1), l3=DIV(NEG(nn),MUL(A0,C0));
    l3=BL(l3,zero,LE(nn,zero));
    l=MAX(l,l3);                                                  // l = upper bound of -Lambda_lo, <=0
    l=_mm256_andnot_pd(off,l);
    // U midpoint
    #define MID(A0,A1,C0,C1,lo2m,hi2) \
      V ui=DIV(one,A1); (void)ui; \
      V u1l=MIN(DIV(NEG(MAX(SUB(s0,C1),zero)),A1),zero); /* -lower of u1 */ \
      V t1=MAX(SUB(s1,C0),zero); V u1h=BL(MIN(DIV(t1,A0),one),zero,LE(t1,zero)); \
      V u2l=MAX(DIV(NEG(sp0),A1),set(-1.0)); \
      V u2h=MIN(DIV(sp1,A0),one); \
      V lo2m=MUL(ADD(u1l,u2l),half), hi2=MUL(ADD(u1h,u2h),half);
    V yl,yh,zl,zh; // yl = upper bound of -lower(Ymid)
    { MID(A0,A1,C0,C1,ml,mh)
      V p=ADD(NEG(Y),MUL(wy,ml)), q=ADD(Y,MUL(wy,mh));   // sa>0
      V p2=ADD(NEG(Y),MUL(wy,mh)), q2=ADD(Y,MUL(wy,ml)); // sa<0: Ymid=Y-wy*U
      yl=BL(p,p2,sga); yh=BL(q,q2,sga); }
    { MID(C0,C1,A0,A1,ml,mh)
      V p=ADD(NEG(Z),MUL(wz,ml)), q=ADD(Z,MUL(wz,mh));
      V p2=ADD(NEG(Z),MUL(wz,mh)), q2=ADD(Z,MUL(wz,ml));
      zl=BL(p,p2,sgb); zh=BL(q,q2,sgb); }
    // products: hi = yh>0 ? yh*h : (-yh)*l ;   -lo = yl>0 ? yl*h : (-yl)*l   (l=-Llo<=0)
    V ph=BL(MUL(yh,h),MUL(NEG(yh),l),LT(yh,zero)), pl=BL(MUL(yl,h),MUL(NEG(yl),l),LT(yl,zero));
    V qh=BL(MUL(zh,h),MUL(NEG(zh),l),LT(zh,zero)), ql=BL(MUL(zl,h),MUL(NEG(zl),l),LT(zl,zero));
    Pt=ADD(Pt,MUL(c,BL(h,l,sb)));  Nt=ADD(Nt,MUL(c,BL(l,h,sb)));
    Pa=ADD(Pa,MUL(c,BL(ph,pl,sb))); Na=ADD(Na,MUL(c,BL(pl,ph,sb)));
    Pb=ADD(Pb,MUL(c,BL(qh,ql,sb))); Nb=ADD(Nb,MUL(c,BL(ql,qh,sb)));
  }
  double U=hsum(sU)+L->cst, F=hsum(sF)+L->cst; if(U<0)U=0; if(F<0)F=0; o->U1=U;o->F=F;
  if(second){
    double p,n;
    #define GR(P,N,G,R) p=hsum(P); n=hsum(N); G=0.5*(p-n); { double r1=p-G, r2=n+G; R=r1>r2?r1:r2; }
    GR(Pt,Nt,o->Gt,o->Rt) GR(Pa,Na,o->Ga,o->Ra) GR(Pb,Nb,o->Gb,o->Rb)
  }
}
typedef struct { double tot, Lp[3], Ln[3]; double exc; long np; double tdens,dmin,e[3]; int ax[3]; double limit; int abort; } ACC;
static void cull(const RL*L,double a,double b,double d,double tm,RL*o){
  int n=0; double cst=L->cst;
  for(int i=0;i<L->n;i++){ if(L->c[i]==0) continue;
    double s=L->X[i]-a*L->Y[i]-b*L->Z[i], es=tm+d*(fabs(L->Y[i])+fabs(L->Z[i]));
    double T1=(fabs(a)+d)*L->wy[i]+(fabs(b)+d)*L->wz[i];
    if(s-es>=T1) continue;                         // never reached
    if(s+es<=0){ cst+= signbit(L->sg[i])?-L->c[i]:L->c[i]; continue; }  // always covered (exact dyadic*integer)
    o->X[n]=L->X[i];o->Y[n]=L->Y[i];o->Z[n]=L->Z[i];o->wy[n]=L->wy[i];o->wz[n]=L->wz[i];o->c[n]=L->c[i];o->sg[n]=L->sg[i];n++; }
  while(n&3){ o->X[n]=100;o->Y[n]=o->Z[n]=0;o->wy[n]=o->wz[n]=1;o->c[n]=0;o->sg[n]=0.0;n++; }
  o->n=n;o->cst=cst;
}
static void node(const RL*L,double a,double b,double d,ACC*A){
  if(A->abort) return;
  double aa=fabs(a),ab=fabs(b),t0=A->e[0]+aa*A->e[1]+ab*A->e[2],tm=t0+d*(A->e[1]+A->e[2]);
  RL C; cull(L,a,b,d,tm,&C);
  int second=(aa>d)||(ab>d); EV v; eval(&C,a,b,d,tm,second,&v); A->np++;
  double area=4*d*d, F3=v.F*v.F*v.F, V1=v.U1*v.U1*v.U1, val=V1, x=V1-F3; int use2=0; double ph=0;
  if(second){
    ph=v.F+(tm*v.Rt+d*(v.Ra+v.Rb)); double gt=fabs(v.Gt), g=gt*t0, u=fabs(v.Ga)+gt*A->e[1], w=fabs(v.Gb)+gt*A->e[2];
    double V2=ph*ph*ph+3*ph*g*g+g*g*g+(ph+g)*(d*d)*(u*u+w*w);
    if(V2+KAP*3*ph*ph*g<V1){ val=V2; use2=1; x=V2-F3; }
  }
  double r=second?ph-v.F:v.F, lo=v.F-OM*r; if(lo<0)lo=0; double xs=val-lo*lo*lo;   // heuristic only
  if(xs>A->tdens && d>A->dmin){ double h=d/2; node(&C,a-h,b-h,h,A);node(&C,a-h,b+h,h,A);node(&C,a+h,b-h,h,A);node(&C,a+h,b+h,h,A); return; }
  A->tot+=area*val; A->exc+=area*xs;
  if(use2){ double k=3*ph*ph*area;            // k is an upper bound of 3 phi^2 area; need exact product => interval
    double kd=-(((-3.0)*ph)*ph*area);          // lower bound (ph>=0)
    double co[3]={1.0,-a,-b};
    for(int i=0;i<3;i++){ double z=v.Gt*co[i], zn=(-v.Gt)*co[i]; // z>=exact, -zn<=exact
      // product of [kd,k] with [-zn,z]
      double up = z>0? k*z : kd*z, dn = zn>0? k*zn : kd*zn; 
      A->Lp[A->ax[i]]+=up; A->Ln[A->ax[i]]+=dn; } }
  if(A->exc>A->limit) A->abort=1;
}
static void jumps(const int (*rq)[MAXK][MAXK],int ax,RI*R){ // rq: density seen, integer
  int a1=(ax+1)%3,a2=(ax+2)%3; R->n=0;
  for(int q=0;q<=K;q++){ int J[MAXK][MAXK],B[MAXK][MAXK],used[MAXK][MAXK]; memset(used,0,sizeof used);memset(B,0,sizeof B);
    for(int y=0;y<K;y++)for(int z=0;z<K;z++){ int c[3]; c[a1]=y;c[a2]=z; int hi=0,lo=0; if(q<K){c[ax]=q;hi=rq[c[0]][c[1]][c[2]];} if(q>0){c[ax]=q-1;lo=rq[c[0]][c[1]][c[2]];} J[y][z]=hi-lo; }
    for(;;){ int best=0,by=0,bz=0,bh=0,bw=0;
      for(int y=0;y<K;y++)for(int z=0;z<K;z++) if(J[y][z]&&!used[y][z]){ int w=K-z;
        for(int h=1;y+h<=K;h++){ int ww=0; while(ww<w&&!used[y+h-1][z+ww]&&J[y+h-1][z+ww]==J[y][z])ww++; w=ww; if(!w)break; if(h*w>best){best=h*w;by=y;bz=z;bh=h;bw=w;} } }
      if(!best)break; int n=R->n++; assert(n<MAXR-4); R->q[n]=q;R->y0[n]=by;R->y1[n]=by+bh;R->z0[n]=bz;R->z1[n]=bz+bw;R->j[n]=J[by][bz];
      for(int y=by;y<by+bh;y++)for(int z=bz;z<bz+bw;z++){used[y][z]=1;B[y][z]+=J[by][bz];} }
    assert(!memcmp(B,J,0)); for(int y=0;y<K;y++)for(int z=0;z<K;z++)assert(B[y][z]==J[y][z]); }
}
typedef struct { RI R[3]; int cell[3]; } QD;
static long long gpatch=0,gbox=0,gacc=0,gfail=0; static double gmax=0,gminT=0; static double celltop[MAXK][MAXK][MAXK];
static void mklist(const RI*R,int ax,const double*c,int sa,int sb,RL*L){ int a1=(ax+1)%3,a2=(ax+2)%3; L->n=0;L->cst=0; double h=1.0/K;
  for(int i=0;i<R->n;i++){ int n=L->n++; L->X[n]=R->q[i]*h-c[ax]; L->Y[n]=(sa>0?R->y0[i]:R->y1[i])*h-c[a1]; L->Z[n]=(sb>0?R->z0[i]:R->z1[i])*h-c[a2];
    L->wy[n]=(R->y1[i]-R->y0[i])*h;L->wz[n]=(R->z1[i]-R->z0[i])*h; L->c[n]=abs(R->j[i])*L->wy[n]*L->wz[n]; L->sg[n]=R->j[i]<0?-0.0:0.0; } }
static void box(const QD*Q,const double*c,const double*e,int depth){
  { volatile double x=1.0,y=3.0,r=x/y,r2=-((-x)/y); if(!(r>r2)){fprintf(stderr,"rounding mode lost\n");exit(3);} }
  assert(depth<=33);
  // symmetry of the cell: equal indices => may assume p sorted (checked invariance of the table in main)
  if(SYM){ for(int i=0;i<2;i++) if(Q->cell[i]==Q->cell[i+1] && c[i]-e[i]>=c[i+1]+e[i+1]) return; }
  #pragma omp atomic
  gbox++;
  RL Ls[12]; double sa[12],sb[12]; int n=0,axs[12];
  for(int ax=0;ax<3;ax++)for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2){ mklist(&Q->R[ax],ax,c,s,t,&Ls[n]); axs[n]=ax;sa[n]=s*0.5;sb[n]=t*0.5;n++; }
  // heuristic estimate E0 of sup T over the box (8x8 midpoint rule + gradient); tolerance from the slack
  double gr[3]={0,0,0}, est=0, emax=fmax(e[0],fmax(e[1],e[2])), bound=1e9; long np=0; int ok=0;
  for(int m=0;m<12;m++){ int ax=axs[m],a1=(ax+1)%3,a2=(ax+2)%3; double d=0.5/8; RL C;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){ double a=2*sa[m]*(2*i+1)*d,b=2*sb[m]*(2*j+1)*d; cull(&Ls[m],a,b,d/4,0,&C); EV v; eval(&C,a,b,d/4,0,1,&v); np++;
      double g=4*d*d*v.F*v.F; est+=g*v.F; g*=3*v.Gt; gr[ax]+=g;gr[a1]-=a*g;gr[a2]-=b*g; } }
  double lin=0; for(int i=0;i<3;i++)lin+=fabs(gr[i])*e[i];
  double E0=(est+lin)/DEN, slack=tau-E0, th=THETA;
  for(int pass=0;pass<NPASS&&!ok&&slack>1e-4;pass++){
    ACC A; memset(&A,0,sizeof A); A.tdens=th*slack*DEN/12; A.dmin=DMINF*emax; if(A.dmin<1.0/16384)A.dmin=1.0/16384; A.limit=slack*DEN*3;
    for(int m=0;m<12&&!A.abort;m++){ int ax=axs[m],a1=(ax+1)%3,a2=(ax+2)%3; A.ax[0]=ax;A.ax[1]=a1;A.ax[2]=a2;A.e[0]=e[ax];A.e[1]=e[a1];A.e[2]=e[a2];
      node(&Ls[m],sa[m],sb[m],0.5,&A); }
    np+=A.np; if(A.abort)break;
    double t=A.tot; for(int i=0;i<3;i++){ double x=A.Lp[i]>A.Ln[i]?A.Lp[i]:A.Ln[i]; t+=x*e[i]; }
    bound=t/DEN; ok=bound<=tau;
    if(getenv("DBG"))printf("  pass%d th=%.3g np=%ld E0=%.4f tot=%.4f exc=%.4f bound=%.4f\n",pass,th,A.np,E0,A.tot/DEN,A.exc/DEN,bound);
    if(bound-E0>2*slack)break; th*=0.35;
  }
  if(getenv("DBG")) printf("cell %d%d%d d%d c=%.4f %.4f %.4f e=%.4f E0=%.4f slack=%.4f bound=%.4f np=%ld ok=%d\n",Q->cell[0],Q->cell[1],Q->cell[2],depth,c[0],c[1],c[2],emax,E0,slack,bound,np,ok);
  #pragma omp atomic
  gpatch+=np;
  if(ok){
    #pragma omp critical
    { gacc++; if(bound>gmax)gmax=bound; double*t=&celltop[Q->cell[0]][Q->cell[1]][Q->cell[2]]; if(bound>*t)*t=bound; }
    return; }
  if(depth>=33){
    #pragma omp critical
    { gfail++; if(gfail<20)printf("FAIL at box c=(%.10g,%.10g,%.10g) est %.6f\n",c[0],c[1],c[2],E0); }
    return; }
  int s=0; double bs=-1; for(int i=0;i<3;i++){ double w=e[i]*(1+1e-3*(fabs(gr[i])/(1+fabs(gr[0])+fabs(gr[1])+fabs(gr[2])))); if(w>bs){bs=w;s=i;} }
  for(int sg=-1;sg<=1;sg+=2){ double c2[3]={c[0],c[1],c[2]},e2[3]={e[0],e[1],e[2]}; e2[s]/=2; c2[s]+=sg*e2[s];
    #pragma omp task firstprivate(c2,e2)
    box(Q,c2,e2,depth+1); }
}
int main(int ac,char**av){
  if(getenv("THETA"))THETA=atof(getenv("THETA")); if(getenv("DMINF"))DMINF=atof(getenv("DMINF")); if(getenv("KAP"))KAP=atof(getenv("KAP"));
  if(getenv("TD0"))TD0=atof(getenv("TD0"));
  if(getenv("NPASS"))NPASS=atoi(getenv("NPASS"));
  if(getenv("OM"))OM=atof(getenv("OM"));
  FILE*f=fopen(av[1],"r"); tau=atof(av[2]); tau=nextafter(tau,0); if(ac>3)SYM=atoi(av[3]); int fc[3]={-1,-1,-1}; if(ac>6)for(int i=0;i<3;i++)fc[i]=atoi(av[4+i]);
  if(fscanf(f,"%d %d",&K,&scale)!=2)return 2;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++)if(fscanf(f,"%d",&rho[i][j][l])!=1)return 2;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++)if(fscanf(f,"%d",&rnk[i][j][l])!=1)return 2;
  assert((K&(K-1))==0);
  long tot=0; for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++)tot+=rho[i][j][l];
  printf("k=%d scale=%d sum rho=%ld M=%ld/%d tau=%.17g sym=%d\n",K,scale,tot,tot,scale*K*K*K,tau,SYM);
  if(SYM){ for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++){ assert(rho[i][j][l]==rho[j][i][l]&&rho[i][j][l]==rho[i][l][j]); assert(rnk[i][j][l]==rnk[j][i][l]&&rnk[i][j][l]==rnk[i][l][j]); } printf("permutation invariance of rho and rank: checked\n"); }
  double t0=omp_get_wtime(); static QD*Qs; Qs=calloc(K*K*K,sizeof(QD)); int nq=0,mr=0;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int l=0;l<K;l++){ if(!rho[i][j][l])continue; if(SYM&&!(i<=j&&j<=l))continue; if(fc[0]>=0&&(fc[0]!=i||fc[1]!=j||fc[2]!=l))continue;
    static int rq[MAXK][MAXK][MAXK]; for(int x=0;x<K;x++)for(int y=0;y<K;y++)for(int z=0;z<K;z++)rq[x][y][z]=rnk[x][y][z]<=rnk[i][j][l]?rho[x][y][z]:0;
    QD*q=&Qs[nq++]; q->cell[0]=i;q->cell[1]=j;q->cell[2]=l; for(int ax=0;ax<3;ax++){jumps(rq,ax,&q->R[ax]); if(q->R[ax].n>mr)mr=q->R[ax].n;} }
  printf("cells %d, max rectangles per chart %d\n",nq,mr); fflush(stdout);
  #pragma omp parallel
  { fesetround(FE_UPWARD);
    #pragma omp single
    DEN=-(((-3.0*scale)*scale*scale)*1.2020569);   // exact integer times lower bound of zeta(3), rounded down
    #pragma omp single
    for(int i=0;i<nq;i++){ double c[3],e[3]; for(int a=0;a<3;a++){c[a]=(2*Qs[i].cell[a]+1)/(2.0*K);e[a]=0.5/K;}
      QD*q=&Qs[i];
      #pragma omp task firstprivate(c,e,q)
      box(q,c,e,0); }
  }
  fesetround(FE_TONEAREST);
  printf("%s: accepted boxes %lld, boxes tried %lld, patch evaluations %lld, failures %lld, largest accepted bound %.9f, %.1f s\n",gfail?"FAIL":"PASS",gacc,gbox,gpatch,gfail,gmax,omp_get_wtime()-t0);
  return gfail!=0;
}

// Poids (vecteur de Perron) du certificat exponentiel. Entrée : fichier de coups "Q J", puis par état j r k lambda j2 x0 ; sortie : "Q J" et les poids.
// Rien ici n'est à croire : verify_ld.py contrôle le résultat en arithmétique exacte.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <algorithm>
using namespace std; typedef long double D;
int main(int c,char**v){double th=atof(v[2]),P=atof(v[3]);FILE*f=fopen(v[1],"r");int Q,J;if(fscanf(f,"%d %d",&Q,&J)!=2)return 1;int n=Q*J;vector<int>j2(n),x0(n),sl(n);vector<D>m(n),w(n,1),z(n);
 for(int q=0;q<n;q++){int j,r,k,l,a,b;if(fscanf(f,"%d %d %d %d %d %d",&j,&r,&k,&l,&a,&b)!=6)return 1;int s=(j-1)*Q+r;j2[s]=a-1;sl[s]=Q/l;x0[s]=((b%sl[s])+sl[s])%sl[s];m[s]=powl(2,th*k)*powl(l,-1-P);}
 map<pair<int,int>,vector<D>>C;for(int s=0;s<n;s++)C[{j2[s],sl[s]}].resize(sl[s]);
 for(int it=0;it<20000;it++){for(auto&p:C){fill(p.second.begin(),p.second.end(),0);int o=p.first.first*Q,l=p.first.second;for(int r=0;r<Q;r++)p.second[r%l]+=w[o+r];}
  D M=0,mx=0;for(int s=0;s<n;s++){z[s]=m[s]*C[{j2[s],sl[s]}][x0[s]];mx=max(mx,z[s]/w[s]);M=max(M,z[s]);}
  if(it%500==0)fprintf(stderr,"%d rapport max %.8Lf\n",it,mx);
  if(mx<0.99985L){fprintf(stderr,"fini %d %.8Lf\n",it,mx);break;}
  for(int s=0;s<n;s++)w[s]=(w[s]+z[s]/M*1.0L)/1.0L;D W=*max_element(w.begin(),w.end());for(auto&y:w)y/=W;}
 printf("%d %d\n",Q,J);for(D y:w)printf("%.17Lg\n",y);}

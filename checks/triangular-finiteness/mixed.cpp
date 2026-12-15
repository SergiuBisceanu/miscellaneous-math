// Independent finite calculation for a referee.  All GL_2 matrices, all x,y,z.
#include <cassert>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Mat=array<int,4>;
int P[16][16],S[16][16],N[16],I[16],V[16],Q[50];
int times(int x,int y){return P[x][y];}
int plusr(int x,int y){return S[x][y];}
int sub(int x,int y){return S[x][N[y]];}
int det(Mat x){return sub(P[x[0]][x[3]],P[x[1]][x[2]]);}
int trace(Mat x){return S[x[0]][x[3]];}
Mat mul(Mat a,Mat b){Mat c; for(int i=0;i<4;i++) c[i]=S[P[a[i&2]][b[i&1]]][P[a[(i&2)+1]][b[(i&1)+2]]]; return c;}
Mat inv(Mat x){int i=I[det(x)]; return {P[x[3]][i],P[N[x[1]]][i],P[N[x[2]]][i],P[x[0]][i]};}
Mat u(int x){return {1,x,0,1};}
Mat v(int x){return {1,0,x,1};}
Mat conj(Mat x,Mat y){return mul(mul(x,y),inv(x));}
Mat comm(Mat x,Mat y){return mul(conj(x,y),inv(y));}
void run(const char* label, int modA,int modB,int w0,int w1,int pi,int q,int e){
 // a + b*w, w^2=w0+w1*w, components reduced modulo modA,modB
 int n=modA*modB; Q[0]=1; for(int k=1;k<=e*3;k++) Q[k]=Q[k-1]*q; assert(Q[e]==n);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){
   int a=x%modA,b=x/modA,c=y%modA,d=y/modA;
   P[x][y]=(a*c+w0*b*d)%modA+modA*((a*d+b*c+w1*b*d)%modB);
   S[x][y]=(a+c)%modA+modA*((b+d)%modB);
   if(!S[x][y]) N[x]=y;
   if(P[x][y]==1) I[x]=y;
 }
 for(int x=0;x<n;x++) V[x]=0;
 int power=1;for(int k=1;k<=e;k++){power=P[power][pi];for(int y=0;y<n;y++)V[P[power][y]]=k;}
 assert(!power); for(int x=0;x<n;x++) {int count=0; for(int y=0;y<n;y++)count+=!P[x][y];assert(count==Q[V[x]]);}
 assert(V[comm(comm(u(1),v(1)),comm(u(1),v(pi)))[2]]==1);
 unsigned long long all=0,matrices=0,good=0,triples=0;int maxmult=0;
 for(int index=0;index<n*n*n*n;index++){
   int a=index%n,b=index/n%n,c=index/n/n%n,d=index/n/n/n;
   Mat A={a,b,c,d};int D0=det(A);if(V[D0])continue;
   ++all; int h=min({V[c],V[b],V[sub(a,d)]});
   assert(min({V[c],V[conj(v(1),A)[2]],V[conj({0,N[1],1,0},A)[2]]})==h);
   if(V[c]!=h)continue; ++matrices;
   int cnt[5][4096]={}; Mat M[16],IM[16];for(int t=0;t<n;t++){M[t]=conj(u(t),A);IM[t]=inv(M[t]);}
   for(int x=0;x<n;x++)for(int y=0;y<n;y++){
    Mat H=mul(M[x],IM[y]);
    for(int z=0;z<n;z++){
     ++triples;
     Mat F=mul(H,M[z]); int r=sub(x,y),s=sub(z,y),p=P[r][s];
     int D=S[1][P[P[c][c]][P[p][I[D0]]]];
     assert(F[2]==P[c][D]);assert(F[0]==S[P[a][D]][P[c][S[P[x][D]][s]]]);
     assert(F[3]==sub(P[d][D],P[c][S[P[z][D]][r]]));
     assert(trace(F)==S[P[trace(A)][D]][P[P[P[c][c]][c]][P[sub(r,s)][P[p][I[D0]]]]]);
     int lo=1+max({V[r],V[s],V[S[r][s]],V[D]});if(lo>e)continue;
     ++good; assert(V[p]+V[D]<=2*(lo-1));
     int key=F[2]+n*(F[0]+n*trace(F));
     for(int k=lo;k<=e;k++){
        int m=++cnt[k][key];maxmult=max(m,maxmult);
        assert(7*h+3*(k-1)>=3*e || m<=2*Q[7*h+3*(k-1)]);
     }
    }
   }
 }
 printf("%s  GL=%llu selected=%llu all triples=%llu retained at e=%llu max-fibre (3 entries)=%d\n",label,all,matrices,triples,good,maxmult);
}
int main(){run("Z2[sqrt(2)]/(sqrt(2))^3",4,2,2,0,4,2,3);run("Z2[sqrt(2)]/(sqrt(2))^4",4,4,2,0,4,2,4);run("GR(4,2)",4,4,3,3,2,4,2);}

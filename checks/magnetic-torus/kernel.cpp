// Exterior double layer for a mirror-symmetric periodic surface. Each (source,
// normal) is on the upper half of one rotational cell. Normals include dS/(4 pi).
#include <cmath>
#include <vector>
#include <thread>
#include <algorithm>
struct P {double x,y,z;};
struct S {P p,n; double c,s;};
template<class F> void parallel_for(int length,F work) {
  std::vector<std::thread> v;
  int nt=std::min(5,length);
  for(int l=0;l<nt;l++) v.emplace_back([=]{
      for(int i=l*length/nt;i<(l+1)*length/nt;i++) work(i);
  });
  for(auto &t:v)t.join();
}
// mode=0: boundary operator u -> u_i - sum K_ij(u_j-u_i)
// mode=1: Bz of the exterior double layer at targets off the surface
// mode=2: plain double-layer potential at targets off the surface
extern "C" void assemble(int mode,int m,int n,int rows,const P* x,const P* y,
                          const P* normals, double* out) {
  std::vector<S> src(n*m);
  for(int k=0;k<m;k++){
    double a=2*std::acos(-1.)*k/m;
    double c=std::cos(a), s=std::sin(a);
    auto rot=[=](const P &p){return P{p.x*c-p.y*s,p.x*s+p.y*c,p.z};};
    for(int j=0;j<n;j++) src[k*n+j]={rot(y[j]),rot(normals[j]),c,s};
  }
  parallel_for(rows,[&](int i){
    double sum=0;
    double *row=out+2LL*n*i;
    std::fill(row,row+2*n,0.);
    for(int k=0;k<m;k++) {
      const auto* base=src.data()+n*k;
      for(int j=0;j<n;j++) {
        const auto &s=base[j];
        const double dx=x[i].x-s.p.x,dy=x[i].y-s.p.y,dz=x[i].z-s.p.z,dw=x[i].z+s.p.z;
        const double u=dx*dx+dy*dy, v=dx*s.n.x+dy*s.n.y;
        const double r2=u+dz*dz,t2=u+dw*dw;
        const double a=(mode==0 && !k && i==j)?0.:1./std::sqrt(r2), b=1./std::sqrt(t2);
        double h;
        {
          const double a3=a*a*a,b3=b*b*b, ga=(v+dz*s.n.z)*a3,gb=(v-dw*s.n.z)*b3;
          if(mode==0) {h=-ga-gb;sum-=h;}
          else if(mode==2) h=ga+gb;
          else h=s.n.z*(a3-b3)-3*(dz*ga*a*a+dw*gb*b*b);
        }
        row[2*j]+=h*s.c;
        row[2*j+1]+=h*s.s;
      }
    }
    if(!mode) row[2*i]+=1.+sum;
  });
}

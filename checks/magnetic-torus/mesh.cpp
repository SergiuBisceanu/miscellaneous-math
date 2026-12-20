// Orthographic hidden surface removal for a mesh with sampled parameters.
// Input per vertex: image x, image y, depth, unit normal, phi and theta.
#include <algorithm>
#include <cmath>
extern "C" void draw(int w, int h, int rows, int cols, const double* m, float* buffer) {
    auto triangle=[&](const double* a,const double* b,const double* c) {
        const double bx=b[0]-a[0], by=b[1]-a[1], cx=c[0]-a[0], cy=c[1]-a[1];
        const double det=bx*cy-cx*by;
        if(std::abs(det)<1e-14)return;
        int left=std::max(0,(int)std::ceil(std::min({a[0],b[0],c[0]})));
        int right=std::min(w-1,(int)std::floor(std::max({a[0],b[0],c[0]})));
        int top=std::max(0,(int)std::ceil(std::min({a[1],b[1],c[1]})));
        int bot=std::min(h-1,(int)std::floor(std::max({a[1],b[1],c[1]})));
        for(int j=top;j<=bot;j++)for(int i=left;i<=right;i++){
            const double x=i-a[0],y=j-a[1];
            double v=(x*cy-y*cx)/det,q=(y*bx-x*by)/det,u=1-v-q;
            if (std::min({u,v,q}) < -1e-9) continue;
            float* dst=buffer+6*(j*w+i);
            double z=a[2]*u+b[2]*v+c[2]*q;
            if(z>dst[0]){
                dst[0]=z;
                for(int l=3;l<8;++l)dst[l-2]=a[l]*u+b[l]*v+c[l]*q;
            }
        }
    };
    for(int i=0;i<rows-1;++i)for(int j=0;j<cols-1;++j){
        auto a=m+8*(i*cols+j);
        auto b=a+8*cols;
        triangle(a,a+8,b);
        triangle(b,b+8,a+8);
    }
}

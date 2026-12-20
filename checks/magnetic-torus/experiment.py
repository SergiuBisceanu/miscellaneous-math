"""Run from this directory. The numbers in results/ are synthetic.
Coefficient Bz/b is dimensionless, multiply by 1000 for microtesla per mT.
"""
from forward import ROOT, solve, solve_surface, sensors, measure, matrix
import numpy as np
from numpy import pi
import csv
from itertools import combinations

OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
# First three grids use the same smooth map. Last grid varies clustering.
GEOM={
 2:[(24,128,.5,0.),(36,192,.5,0.),(48,256,.5,0.),(44,238,.36,.065)],
 7:[(28,48,.5,.18),(48,80,.5,.18),(72,120,.5,.18),(64,108,.61,.09)],
 24:[(56,60,.65,.38),(72,80,.65,.38),(96,106,.65,.38),(98,106,.72,.54)]}
NAMES=['coarse','middle','fine','alternate']
def write(name,keys,rows):
    with open(OUT/(name+'.csv'),'w',newline='') as f:
        c=csv.writer(f,lineterminator='\n')
        c.writerow(keys.split())
        c.writerows(rows)

def sphere_test():
    # Unit sphere. Analytic potential x(1+1/(2 r^3)) outside.
    x,w=sensors()
    m=12
    data=[]
    for a,b in [(10,6),(20,12),(40,24),(80,48),(120,72)]:
        t,p=np.meshgrid((np.arange(a)+.5)*pi/(2*a),(np.arange(b)+.5)*2*pi/(b*m))
        t,p=t.ravel(),p.ravel()
        y=np.column_stack([np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)])
        n=y*(np.sin(t)*pi/(4*m*a*b))[:,None]
        _,_,u,res=solve_surface(m,y,n)
        pred=measure(x,m,y,n,u)
        exact=-1.5*x[:,2]*(x[:,0]+1j*x[:,1])/1.5**5
        data.append([a,b,res,np.max(abs(u-1.5*(y[:,0]+1j*y[:,1]))),np.max(abs(pred-exact))])
    write('sphere_control','meridian azimuth residual max_abs_surface_error max_abs_Bz_error',data)
    print('unit sphere',data)
    assert data[-1][-1]<1.e-5 and data[-1][-1]<data[0][-1]/100

def inside_test(m,y,n,u):
    p=(np.arange(48)+.17)*2*pi/m/48
    test=np.vstack([np.column_stack([r*np.cos(p),r*np.sin(p),np.full(48,d)])
                    for r,d in [(1.,0),(.93,.018),(1.008,-.012)]])
    it=matrix(m,y,n,test,2)@u+test[:,0]+1j*test[:,1]
    bz=measure(test,m,y,n,u)
    return abs(it).max(),abs(bz).max()

def main():
    sphere_test()
    x,w=sensors()
    dense,dw=sensors(1.5,24,168,.37)
    pair=np.array([[np.sqrt(2.),0.,.5],[np.sqrt(2.),0.,-.5]])
    # Meridional scan on the sphere and an azimuthal scan at z=1/2.
    t=np.linspace(-pi/2,pi/2,361)
    mer=np.column_stack((1.5*np.cos(t),np.zeros_like(t),1.5*np.sin(t)))
    p=2*pi*np.arange(336)/336
    ring=np.column_stack((np.sqrt(2.)*np.cos(p),np.sqrt(2.)*np.sin(p),np.full_like(p,.5)))
    # Symmetric pair at different radii and several common placements.
    # Also model a common displacement of both probes along each axis.
    rs=np.linspace(1.3,3,35)
    scale=np.array([[r*np.sqrt(8)/3,0.,sign*r/3] for r in rs for sign in [1,-1]])
    shifts=np.linspace(-.04,.04,161)
    moved=np.array([pos+np.eye(3)[k]*d for k in range(3) for d in shifts for pos in pair])
    # At equal x,y the two probes reject the midplane-even component.
    # All auxiliary sites remain strictly outside the torus (at the closest pair, |z| > .43).
    position={}; radial={}
    # A second staggered grid for the sphere integral, exploiting z symmetry and rotations.
    big,bw=sensors(1.5,48,336,.13)
    bigdata={}
    finer={}; alt={}; dp={}; pairz={}; pa={}; arc={}; circle={}; othercircle={}
    conv=[]
    for m,grids in GEOM.items():
        prev=None
        for label,(a,b,wm,wa) in zip(NAMES,grids):
            y,n,u,res=solve(m,a,b,wm,wa)
            z=measure(x,m,y,n,u).real
            pred=measure(pair,m,y,n,u).real
            assert np.max(abs(z.reshape(12,48)+z.reshape(12,48)[::-1]))<1e-12
            assert abs(sum(pred))<1e-13
            pot,field=inside_test(m,y,n,u)
            dz=np.max(abs(z-prev)) if prev is not None else ''
            area=8*pi*m*np.linalg.norm(n,axis=1).sum()
            conv.append([m,label,a,b,wm,wa,area,res,pot,field,dz,pred[0],np.sqrt(w@z**2)])
            print(*conv[-1],flush=True)
            prev=z
            if label=='fine':
                finer[m]=z
                pairz[m]=pred
                dp[m]=measure(dense,m,y,n,u).real
                arc[m]=measure(mer,m,y,n,u).real
                circle[m]=measure(ring,m,y,n,u).real
                position[m]=measure(moved,m,y,n,u).real.reshape(3,-1,2)
                radial[m]=measure(scale,m,y,n,u).real.reshape(-1,2)
                # Reconstruct the x response from the x+iy potential on one sector.
                upper=big.reshape(48,336,3)[24:,:336//m,:].reshape(-1,3).copy()
                ans=measure(upper,m,y,n,u).reshape(24,-1)
                bb=np.hstack([(ans*np.exp(2j*pi*k/m)).real for k in range(m)])
                bigdata[m]=np.vstack([-bb[::-1],bb]).ravel()
                assert np.max(abs(bigdata[m][::283]-measure(big[::283].copy(),m,y,n,u).real)) < 1.e-11
                assert pot<1.e-6 and field<6e-6
            if label=='alternate':
                alt[m]=z
                pa[m]=pred
                othercircle[m]=measure(ring,m,y,n,u).real
                assert dz<2e-6
    write('refinement','m grid nmer naz warp_theta warp_u area relative_residual max_interior_potential max_interior_Bz max_map_change_vs_previous probe_top rms_Bz',conv)
    def maps(name,pts,wt,d):
        write(name,'site_id x y z weight Bz_over_b_2 Bz_over_b_7 Bz_over_b_24',
              [[i,*point,wt[i] if wt is not None else '',*(d[m][i] for m in GEOM)] for i,point in enumerate(pts)])
    maps('sphere_maps',x,w,finer)
    maps('alternate_maps',x,w,alt)
    maps('staggered_maps',dense,dw,dp)
    maps('two_probes',pair,None,pairz)
    maps('alternate_two_probes',pair,None,pa)
    maps('meridian',mer,None,arc)
    maps('latitude',ring,None,circle)
    maps('alternate_latitude',ring,None,othercircle)
    maps('dense_maps',big,bw,bigdata)
    write('position','shift_axis displacement m top bottom half_difference',
          [[axis,d,m,*position[m][k,j],(position[m][k,j,0]-position[m][k,j,1])/2]
           for k,axis in enumerate('xyz') for j,d in enumerate(shifts) for m in GEOM])
    write('distance','R m top bottom half_difference',
          [[r,m,*radial[m][j],(radial[m][j,0]-radial[m][j,1])/2]
           for j,r in enumerate(rs) for m in GEOM])
    gaps=[]
    for a,b in combinations(GEOM,2):
        dz=finer[a]-finer[b]
        dh=dp[a]-dp[b]
        preds=pairz[a]-pairz[b]
        contrast=np.sqrt(w@dz**2)
        contrast_fine=np.sqrt(dw@dh**2)
        assert np.max(abs(dz))>100*np.max(abs(dz-alt[a]+alt[b]))
        gaps.append([a,b,contrast,contrast_fine,np.sqrt(bw@(bigdata[a]-bigdata[b])**2),np.max(abs(dz)),np.max(abs(dh)),abs(preds[0]),
                     np.max(abs(dz-alt[a]+alt[b]))])
        print('contrast',gaps[-1])
    write('contrasts','a b weighted_rms staggered_rms dense_rms max_576 max_4032 two_probe_gap max_change_alternate',gaps)

if __name__=='__main__':
    main()

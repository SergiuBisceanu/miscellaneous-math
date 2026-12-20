"""Additional checks. Use no azimuthal symmetry reduction on moderate grids."""
from experiment import write, OUT
from forward import surface, solve_surface, measure
import numpy as np
from numpy import pi

def full(m,a,b,wm,wa):
    # Replicate the geometry, solve all rotations as independent unknowns.
    y,n=surface(m,a,b,wm,wa)
    rotations=[]
    for k in range(m):
        t=2*pi*k/m
        c,s=np.cos(t),np.sin(t)
        rotations.append(np.array([[c,s,0],[-s,c,0],[0,0,1.]]))
    Y,N=[np.vstack([v@R for R in rotations]) for v in (y,n)]
    A=solve_surface(m,y,n)
    B=solve_surface(1,Y,N)
    p=2*pi*np.arange(42)/42
    x=np.column_stack([np.sqrt(2)*np.cos(p),np.sqrt(2)*np.sin(p),np.full(42,.5)])
    xr=measure(x,m,*A[:3])
    xf=measure(x,1,*B[:3])
    e=abs(xr-xf).max()
    c=np.fft.rfft(xf.real)*2/42
    assert e < 1e-10
    return [m,a,b,e,abs(c[3]),abs(c[8])]

if __name__=='__main__':
    rows=[full(*s) for s in [(2,20,110,.5,0.),(7,18,40,.5,.18),(24,14,20,.50,.25)]]
    print('Azimuthal reduction vs independent unknowns',rows)
    write('rotation_check','m nmer naz max_Bz_change_unreduced modulus_3_unreduced modulus_8_unreduced',rows)
    # Check angular residual after removing the first harmonic, on both grids.
    curves=[]
    for pre in ('','alternate_'):
        vals=np.loadtxt(OUT/(pre+'latitude.csv'),skiprows=1,usecols=(5,6,7),delimiter=',')*1000
        modes=np.fft.rfft(vals,axis=0)
        modes[1]=0
        curves.append(np.fft.irfft(modes,axis=0))
    write('residual_scan','phi_rad remainder_2_uT remainder_7_uT remainder_24_uT',
          [[2*pi*i/336,*row] for i,row in enumerate(curves[0])])
    print('Angular residual magnitude and alternate-grid change in microtesla')
    print(abs(curves[0]).max(axis=0), abs(curves[0]-curves[1]).max(axis=0))
    ref=np.genfromtxt(OUT.parent/'axial'/'axial_fields.csv',delimiter=',',names=True,dtype=None,encoding='utf-8')
    v=ref[ref['group']=='sphere']
    pts=np.loadtxt(OUT/'sphere_maps.csv',delimiter=',',skiprows=1,usecols=(1,2,3))
    assert np.max(abs(pts-np.stack([v[k][:576] for k in ('x','y','z')],axis=1)))<1e-13
    print('Max axial gap on matching grid',np.ptp(v['Bz'].reshape(3,576),axis=0).max())

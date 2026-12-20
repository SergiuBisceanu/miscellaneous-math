"""An alignment stress test for a ring scan and a single pair.
A translation by the same amount in x applies to every point in a scan.
"""
import numpy as np
from experiment import OUT, GEOM, write
from forward import solve, measure
from noise import NSIM, features
from axial.axial import sheet, sheet_forward, loop_reference

def main():
    # The 42-angle nominal pair scan. Use independent sheet quadrature for the vertical drive.
    phi=np.arange(42)*2*np.pi/42
    p=np.column_stack([np.sqrt(2.)*np.cos(phi),np.sqrt(2.)*np.sin(phi),np.full(42,.5)])
    both=np.vstack([p,p*[1,1,-1]])
    shifts=np.linspace(-.02,.02,41)
    at=(p[None,:,:]+np.outer(shifts,[1.,0.,0.])[:,None,:]).reshape(-1,3)
    shifted=[]
    records=[]
    for m in GEOM:
        axial=sheet_forward(both,sheet(m,128)[0])
        assert np.max(abs(axial-loop_reference(both)))<1e-10
        y,n,u,_=solve(m,*GEOM[m][-1])
        values=1000*measure(at,m,y,n,u).real.reshape(len(shifts),42)
        shifted.append(values)
        for j in range(42):
            records.append([m,j,phi[j],*p[j],axial[j,2]*1000/9,axial[j+42,2]*1000/9,values[20,j],-values[20,j]])
    write('both_drives','m j phi_rad x y upper_z axial_upper_uT axial_lower_uT horizontal_upper_uT horizontal_lower_uT',records)
    shifted=np.array(shifted)
    assert np.max(abs(shifted[:,20]-features('alternate_latitude')))<1e-10
    write('offset_maps','m common_dx j D_uT',
          [[m,d,j,shifted[i,h,j]] for i,m in enumerate(GEOM) for h,d in enumerate(shifts) for j in range(42)])
    rng=np.random.default_rng(90714)
    T=features('latitude')
    data=[]
    for sigma in [0,.5,1,2]:
        for dx in [0.,.01,.02]:
            for i,m in enumerate(GEOM):
                # Draw a common displacement from an equally spaced grid, including endpoints.
                k=round(1000*dx)
                idx=rng.integers(20-k,21+k,size=NSIM)
                obs=shifted[i,idx]+rng.standard_normal((NSIM,42))*sigma/np.sqrt(2)
                for method in ('pair','all','harmonics'):
                    y,temps=obs,T
                    if method=='pair':y,temps=obs[:,:1],T[:,:1]
                    if method=='harmonics':
                        def harm(a):return abs(np.fft.rfft(a,axis=1)[:,[3,8]])/21
                        y,temps=harm(obs),harm(T)
                    cls=np.argmax(y@temps.T-.5*np.sum(temps**2,axis=1),axis=1)
                    counts=np.bincount(cls,minlength=3)
                    data.append([sigma,dx,m,method,*counts,counts[i]/NSIM])
            if sigma==1: print('noise',sigma,'max offset',dx,[np.mean([r[-1] for r in data[-9:] if r[3]==method]) for method in ('pair','all','harmonics')])
    write('offset_trials','sigma_uT max_common_dx true_m method assigned_2 assigned_7 assigned_24 accuracy',data)
    print('axial at P+',records[0][6])

if __name__=='__main__':
    main()

"""Finite-distance check of a prescribed surface current, in the note's units.

Run with Python, NumPy and SciPy. All generated files go beside this script.
The sheet integral contains no wire term. Compare with a separately sampled wire.
"""
from pathlib import Path
import csv
import numpy as np
from scipy.special import ellipk, ellipe

HERE = Path(__file__).resolve().parent
PI = np.pi
M, AMP = 9., .28
NTH, NPH, RAD = 12, 48, 1.5
FOLDS = (2, 7, 24)


def ring_data(r, ct, st, need_field=False):
    """Psi and boundary B from unit-loop elliptic integrals plus -M e_z."""
    rho, z = 1+r*ct, r*st
    d = np.sqrt((1+rho)**2+z**2)
    # Use the known squared distance r^2 from the ring in the complement.
    h = 1-(r/d)**2
    K, E = ellipk(h), ellipe(h)
    if not need_field:
        return d*((2-h)*K-2*E) - M*rho**2/2
    Br = 2*z/(rho*d)*(-K + (1+rho*rho+z*z)*E/r**2)
    Bz = 2/d*(K + (1-rho*rho-z*z)*E/r**2) - M
    return rho, z, Br, Bz


def nodes(n, a):
    """Periodic quadrature after an analytic change of variable near pi."""
    v = np.arange(n)*2*PI/n
    return (v+a*np.sin(v))[:, None], ((1+a*np.cos(v))*2*PI/n)[:, None]


def sheet(m, n):
    # Work in one cell. u=m*phi. Cluster samples near theta=u=pi, where
    # the boundary changes fastest, then rotate the cell around the core.
    t, wt = nodes(n, .55)
    u, wu = nodes(n, .37)
    ct, st = np.cos(t.T), np.sin(t.T)
    f = AMP*np.cos(u)
    a, b = .008, .35
    assert np.all(ring_data(a,ct,st)>f) and np.all(ring_data(b,ct,st)<f)
    for _ in range(49):
        r = (a+b)/2
        inward = ring_data(r,ct,st)>f
        a,b = np.where(inward,r,a), np.where(inward,b,r)
    assert np.max(abs(ring_data(r,ct,st)-f))<5e-12
    rho,z,Br,Bz = ring_data(r,ct,st,True)
    # From dPsi = rho (Bz d rho - Br dz) and Psi(r,t)=f(m phi).
    Pr = rho*(ct*Bz-st*Br)
    assert np.all(Pr<0)
    rt = rho*r*(st*Bz+ct*Br)/Pr
    rp = -m*AMP*np.sin(u)/Pr
    # Area vector X_phi cross X_theta in the local cylindrical frame.
    Nr, Np, Nz = rho*(rt*st+r*ct), -r*rp, -rho*(rt*ct-r*st)
    assert np.max(abs(Nr*Br+Nz*Bz)) < 5e-13
    da = wt.T*wu/m
    area = np.sum(da*np.sqrt(Nr*Nr+Np*Np+Nz*Nz))*m
    # Area-weighted sheet current (N cross B) dphi dtheta / (4 pi).
    Jr = Np*Bz*da/(4*PI)
    Jp = (Nz*Br-Nr*Bz)*da/(4*PI)
    Jz = -Np*Br*da/(4*PI)
    # Poloidal integral of the azimuthal current density is one unit of
    # current through each meridian, by Ampere. Divide out rho dphi.
    current_err = np.max(abs(np.sum(Jp/(rho*wu/m),axis=1)-1))
    phi = (u+2*PI*np.arange(m)[:,None,None])/m
    cp,sp = np.cos(phi), np.sin(phi)
    xyzJ = tuple(np.ascontiguousarray(np.broadcast_to(q,(m,n,n))).ravel()
                 for q in (rho*cp,rho*sp,z,Jr*cp-Jp*sp,Jr*sp+Jp*cp,Jz))
    return xyzJ, area, current_err


def sheet_forward(targets, xyzJ):
    """Direct sum, using only Cartesian sheet positions and current weights."""
    fields = np.empty((len(targets),3))
    X,Y,Z,Jx,Jy,Jz = xyzJ
    # Chunk to limit memory use without changing the mathematical quadrature.
    for i,(x,y,z) in enumerate(targets):
        B = np.zeros(3)
        for j in range(0,len(X),65536):
            k = slice(j,j+65536)
            dx,dy,dz = x-X[k],y-Y[k],z-Z[k]
            d2 = dx*dx+dy*dy+dz*dz
            g = 1./(d2*np.sqrt(d2))
            B[0] += np.sum((Jy[k]*dz-Jz[k]*dy)*g)
            B[1] += np.sum((Jz[k]*dx-Jx[k]*dz)*g)
            B[2] += np.sum((Jx[k]*dy-Jy[k]*dx)*g)
        B[2] -= M
        fields[i]=B
    return fields


def loop_reference(targets):
    """Independent target reference by integrating the wire in real space."""
    t = np.arange(1024)*2*PI/1024
    c,s = np.cos(t),np.sin(t)
    x,y,z = targets.T[:,:,None]
    d2 = (x-c)**2+(y-s)**2+z**2
    g = 2*PI/(1024*d2*np.sqrt(d2))
    return np.column_stack(((z*c*g).sum(1),(z*s*g).sum(1),
                            ((1-x*c-y*s)*g).sum(1)-M))


def sphere():
    mu,w = np.polynomial.legendre.leggauss(NTH)
    a = 2*PI*np.arange(NPH)/NPH
    sin_th = np.sqrt(1-mu**2)[:,None]
    pos = RAD*np.stack((sin_th*np.cos(a),sin_th*np.sin(a),
                         mu[:,None]*np.ones_like(a)),axis=2).reshape(-1,3)
    return pos,np.repeat(w/(2*NPH),NPH)


def test_targets():
    # Extra sites off the regular angular lattice guard against aliasing of
    # harmonics with azimuthal index a multiple of the number of folds.
    a = np.array([.1467,.4958,1.1934,3.5192])
    z = np.array([.059,.275,.379,-.563])
    rho = np.sqrt(RAD**2-z**2)
    return np.vstack(([0.,0.,0.],[0.,0.,np.sqrt(3.)],
                      np.column_stack((rho*np.cos(a),rho*np.sin(a),z))))


def material_targets():
    # Points on the former wire. There is no wire in the final body.
    a = np.array([0.,.2291,1.103,.5*PI,PI])
    return np.column_stack((np.cos(a),np.sin(a),np.zeros_like(a)))


def main():
    sites,w = sphere()
    extra = test_targets()
    target = np.vstack((sites,extra))
    ref = loop_reference(target)
    ref_sphere, ref_extra = ref[:len(sites)],ref[len(sites):]
    assert abs(ref_extra[0,2]-(2*PI-M))<1e-13
    assert abs(ref_extra[1,2]-(PI/4-M))<1e-13
    material = material_targets()
    scans, conv, core = [], [], []
    for m in FOLDS:
        for n in (32,64,128,256):
            current,area,err = sheet(m,n)
            full = sheet_forward(np.vstack((target,material)),current)
            del current
            field = full[:len(sites)]
            other = full[len(sites):len(target)]
            inside = full[len(target):]
            inside_max = np.linalg.norm(inside,axis=1).max()
            d = field-ref_sphere
            e = other-ref_extra
            row = (m,n,n,m*n*n,area,err,np.max(abs(d[:,2])),
                   np.sqrt(np.dot(w,d[:,2]**2)),np.linalg.norm(d,axis=1).max(),
                   abs(e[0,2]),abs(e[1,2]),np.linalg.norm(e[2:],axis=1).max(),inside_max)
            conv.append(row)
            print(*row,flush=True)
            for k,(pt,bs) in enumerate(zip(material,inside)):
                core.append((m,n,k,*pt,*bs,np.linalg.norm(bs)))
        assert np.linalg.norm(d,axis=1).max() < 5e-12
        assert np.linalg.norm(e,axis=1).max() < 5e-12
        assert err < 5e-12
        for k,(pt,bs,bl) in enumerate(zip(target,np.vstack((field,other)),ref)):
            where = ('sphere' if k<len(sites) else
                     ('centre' if k==len(sites) else
                      ('axis' if k==len(sites)+1 else 'extra_sphere')))
            scans.append((m,n,k,where,w[k] if k<len(sites) else 0.,*pt,*bs,*bl,
                          bs[2]-bl[2],np.linalg.norm(bs-bl)))
    with open(HERE/'axial_interior.csv','w',newline='') as stream:
        writer=csv.writer(stream, lineterminator="\n")
        writer.writerow('m n site_id x y z Bx By Bz norm_B'.split())
        writer.writerows(core)
    with open(HERE/'axial_refinement.csv','w',newline='') as stream:
        writer=csv.writer(stream, lineterminator="\n")
        writer.writerow('m n_theta n_phi_per_fold nodes area max_current_error max_abs_Bz_error weighted_rms_Bz_error max_vector_error centre_Bz_error axis_Bz_error extra_sphere_max_vector_error max_material_B'.split())
        writer.writerows(conv)
    with open(HERE/'axial_fields.csv','w',newline='') as stream:
        writer=csv.writer(stream, lineterminator="\n")
        writer.writerow('m n site_id group weight x y z Bx By Bz loop_Bx loop_By loop_Bz delta_Bz norm_delta_B'.split())
        writer.writerows(scans)


if __name__=='__main__':
    main()

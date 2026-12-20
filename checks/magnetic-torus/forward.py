"""Nyström forward solve of the horizontal, zero-period exterior problem.
Length unit = loop radius. Fields in this file are divided by applied magnitude.
The circular filament enters only in specifying the shape.
"""
from pathlib import Path
import ctypes as ct
import subprocess, tempfile
import numpy as np
from numpy import pi
from scipy.special import ellipk,ellipe
from scipy.sparse.linalg import gmres

ROOT=Path(__file__).resolve().parent
def compile_kernel():
    with tempfile.TemporaryDirectory() as td:
        lib=Path(td)/'kernel.so'
        subprocess.run(['c++','-O3','-std=c++17','-pthread','-fPIC','-shared',
                         str(ROOT/'kernel.cpp'),'-o',str(lib)],check=True)
        a=ct.CDLL(str(lib)).assemble
        a.argtypes=[ct.c_int]*4+[ct.c_void_p]*4
        a.restype=None
        return a
assemble=None
def matrix(m,y,norm,x=None,mode=0):
    global assemble
    if assemble is None: assemble=compile_kernel()
    x=y if x is None else x
    assert all(t.dtype==np.float64 and t.flags.c_contiguous and t.shape[1]==3 for t in (x,y,norm))
    A=np.empty((len(x),len(y)),complex)
    assemble(mode,m,len(y),len(x),x.ctypes.data,y.ctypes.data,norm.ctypes.data,A.ctypes.data)
    return A

def surface(m,nmer,naz,warp=.45,azwarp=0.):
    # Mirror across z=0. One rotational cell, with coordinates (theta,phi).
    # Cluster theta near the wide inner rim, preserving smooth periodicity.
    t,v=np.meshgrid((np.arange(nmer)+.5)*pi/nmer,(np.arange(naz)+.5)*2*pi/naz, indexing='ij')
    t,v=t.ravel(),v.ravel()
    theta=t+warp*np.sin(t)
    vw=1+azwarp*np.cos(v)
    v=v+azwarp*np.sin(v)
    phi=v/m
    c,s=np.cos(theta),np.sin(theta)
    def flux(r):
        x=1+r*c
        L=np.sqrt(r*r+4*x)
        q=4*x/L**2
        return L*((2-q)*ellipk(q)-2*ellipe(q))-4.5*x*x
    val=.28*np.cos(v)
    lo,hi=.005,.35
    for _ in range(46):
        r=(lo+hi)/2
        inner=flux(r)>val
        lo,hi=np.where(inner,r,lo),np.where(inner,hi,r)
    assert np.max(abs(flux(r)-val))<2e-11
    x,z=1+r*c,r*s
    L=np.sqrt(r*r+4*x)
    q=4*x/L**2
    K,E=ellipk(q),ellipe(q)
    # Derivatives of the geometry function .28 cos(m phi) - Psi(x,z).
    gx=-x*(2/L*(K+(1-x*x-z*z)*E/r**2)-9)
    gz=2*z/L*(-K+(1+x*x+z*z)*E/r**2)
    gp=-.28*m*np.sin(v)/x
    gr=gx*c+gz*s
    assert gr.min()>0
    cp,sp=np.cos(phi),np.sin(phi)
    y=np.column_stack([x*cp,x*sp,z])
    nds=np.column_stack([gx*cp-gp*sp,gx*sp+gp*cp,gz])
    nds*=(vw*(r*x/gr)*(1+warp*np.cos(t))*pi/(2*m*nmer*naz))[:,None]
    return y,nds

def sensors(radius=1.5,nt=12,na=48,shift=0.):
    u,w=np.polynomial.legendre.leggauss(nt)
    u=np.repeat(u,na)
    phi=np.tile((np.arange(na)+shift)*2*pi/na,nt)
    a=np.sqrt(1-u*u)
    return radius*np.column_stack([a*np.cos(phi),a*np.sin(phi),u]),np.repeat(w,na)/(2*na)

def solve(m,nmer,naz,warp=.45,azwarp=0.):
    y,n=surface(m,nmer,naz,warp,azwarp)
    return solve_surface(m,y,n)

def solve_surface(m,y,n):
    A=matrix(m,y,n)
    # Re(U) is the x experiment, Im(U) the y experiment.
    b=y[:,0]+1j*y[:,1]
    trace,flag=gmres(A,b,rtol=3e-13,atol=0,restart=64,maxiter=10)
    resid=np.linalg.norm(A@trace-b)/np.linalg.norm(b)
    assert not flag and resid<1.e-11
    return y,n,trace,resid

def measure(x,m,y,n,trace):
    # The applied horizontal field has no z component.
    return np.concatenate([matrix(m,y,n,x[k:k+256],1)@trace for k in range(0,len(x),256)])

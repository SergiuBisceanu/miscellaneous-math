"""Orthographic projections. Uses the repository's magnetic-torus depth buffer.
Grids parametrize surfaces. No field lines are inferred from the mesh.
"""
from pathlib import Path
import tempfile, subprocess, ctypes
import numpy as np
from numpy import sin,cos,pi,sqrt
from scipy.ndimage import maximum_filter,minimum_filter
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt
P = Path(__file__).resolve().parent
DEST = P.parents[1]/'papers/puthoff/figures'
RED = np.array([153.,31.,55.])/255

def pose(a,b,c):
    def r(i,j,x):
        M=np.eye(3)
        M[i,i]=M[j,j]=cos(x)
        M[i,j]=-sin(x); M[j,i]=sin(x)
        return M
    return (r(0,1,c)@r(0,2,b)@r(1,2,a)).T

def vec(*args):
    return np.stack(np.broadcast_arrays(*args),axis=2)

def proj(mesh,draw,w,h,span,mode):
    X,u,v=mesh
    n=np.cross(np.gradient(X,axis=0),np.gradient(X,axis=1))
    n/=np.maximum(1e-12,np.linalg.norm(n,axis=2,keepdims=True))
    scale=.5*w/span
    Z=X.copy()
    Z[:,:,0]=w*.5+X[:,:,0]*scale
    Z[:,:,1]=h*.5-X[:,:,1]*scale
    data=np.ascontiguousarray(np.concatenate((Z,n,u[...,None],v[...,None]),axis=2))
    buf=np.zeros((h,w,6),np.float32)
    buf[:,:,0]=-40
    draw(w,h,*X.shape[:2],data.ctypes.data,buf.ctypes.data)
    d,a,b,c,u,v=buf.transpose(2,0,1)
    back=c<0
    a[back]*=-1;b[back]*=-1;c[back]*=-1
    mask=d>-39.
    key=-.505*a+.733*b+.456*c
    bounce=.39*a-.78*b+.33*c
    spec=np.clip(-.295*a+.427*b+.854*c,0,1)**17
    paper=.18+.75*sqrt(np.clip(.438+.56*key,.008,1))+.12*spec+.106*np.clip(bounce,0,1)**4
    paper+=.04*np.exp(-((b+.774)/.11)**2)-.07*(1-c.clip(0,1))**2
    if mode=='quadric': paper=.38+.61*paper
    rgb=np.repeat(paper[:,:,None],3,axis=-1)
    def paint(alpha,col):
        rgb[:]+=np.clip(alpha,0,1)[...,None]*(col-rgb)
    def line(z,f=1,periodic=True):
        z=z*f
        if periodic:
            z=np.sin(z*.5)*2.
        dy,dx=np.gradient(z)
        return abs(z)/np.clip(np.hypot(dx,dy),.000001,.15)
    vis=np.clip(c*5,0,1)
    if mode=='quadric':
        for sign in (-1,1):
            paint(.67*vis*np.clip(2.2-line(u+sign*np.arctan(v),18),0,1),.2)
        paint(.87*np.clip(3.2-line(v,1,False),0,1),.18)
        t=.72
        path=line(v-(t*t/(2-t*t))*np.sqrt(1+v*v)*np.sin(u),1,False)
        paint(11-path,1.)
        paint(7.5-path,RED)
    else:
        paint(.5*vis*np.clip(1.95-line(u,14),0,1),.13)
        paint(.37*vis*np.clip(1.65-line(v,8),0,1),.23)
        mark=line(v,2)
        if mode=='torus': mark=line(u-.33,2)
        if mode=='lobe': mark=line(v-.2,2)
        paint(8-mark,1.)
        paint(5.5-mark,RED)
    abrupt=maximum_filter(d,7)-minimum_filter(d,7)
    paint(.95*np.clip((abrupt-.099)/.079,0,1),.04)
    paint(.99*(mask & ~minimum_filter(mask,11)),.04)
    rgb[~mask]=1.
    return (np.clip(rgb,0,1)*255+.5).astype('uint8')

def obj(name):
    u,v=np.meshgrid(np.linspace(-pi,pi,560),np.linspace(-pi/2,pi/2,501),indexing='ij')
    if name=='sphere':
        X=vec(cos(v)*sin(u),sin(v),cos(v)*cos(u))@pose(-.46,0,.26)
    elif name=='torus':
        v=v*2
        R=.95+.302*cos(v)
        X=vec(R*cos(u),R*sin(u),.302*sin(v))@pose(.99,0,.19)
    elif name=='lobe':
        a=-1+5.14*.5*(1-cos(pi*np.linspace(0,1,901)))
        u,v=np.meshgrid(np.linspace(-pi,pi,480),a,indexing='ij')
        right=3.62
        q=np.maximum(0,(1-v*v))
        p=np.maximum(0,(.52**2-(v-right)**2))
        r=sqrt(q+p)
        inside=(v>0)&(v<right)
        for center,R in [(0,1),(right,.52)]:
            z=np.abs(v-center)
            y=R*R-z*z
            take=inside&(z<1.09*R)
            r[take]=sqrt(.053**2+np.logaddexp(0,(y[take]-.053**2)/(.017*R))*.017*R)
        r[inside]=np.maximum(r[inside],.053)
        X=vec(v-1.57,r*sin(u),r*cos(u))@pose(0,-.31,.217)
    else:
        v=v*.76
        X=vec(sqrt(1+v*v)*cos(u),v,sqrt(1+v*v)*sin(u))@pose(-.22,0,-.15)
    return X,u,v

def save(f,name):
    f.savefig(DEST/(name+'.pdf'),dpi=660,metadata={'Title':name,'CreationDate':None})
    plt.close(f)

def bodies(draw):
    f=plt.figure(figsize=(6.3,1.56))
    for name,x,w,s in [('sphere',0,1.66,1.11),('torus',1.72,1.93,1.32),('lobe',3.71,2.59,2.65)]:
        ax=f.add_axes([x/6.3,0,w/6.3,1])
        ax.imshow(proj(obj(name),draw,round(680*w),1061,s,name),interpolation='lanczos')
        ax.axis('off')
    save(f,'bodies')
    f=plt.figure(figsize=(2.18,2.12))
    ax=f.add_axes([0,0,1,1])
    ax.imshow(proj(obj('quadric'),draw,1560,1517,1.87,'quadric'),interpolation='lanczos')
    ax.axis('off')
    save(f,'incidence')

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        lib=Path(work)/'draw.so'
        subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(P.parent/'magnetic-torus/mesh.cpp'),'-o',str(lib)],check=True)
        draw=ctypes.CDLL(str(lib)).draw
        draw.restype=None
        draw.argtypes=[ctypes.c_int]*4+[ctypes.c_void_p]*2
        bodies(draw)

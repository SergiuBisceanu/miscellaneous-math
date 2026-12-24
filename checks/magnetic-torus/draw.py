"""Draw the exact zero-flux examples of the paper. All geometry is in
dimensionless cylindrical coordinates. mesh.cpp rasterizes the parametric
surfaces with a depth buffer. TeX labels are placed in physical coordinates."""
from pathlib import Path
import ctypes, subprocess, sys, tempfile
import numpy as np
from scipy.special import ellipk,ellipe
from scipy.ndimage import maximum_filter,minimum_filter,gaussian_filter
from scipy.integrate import quad
from scipy.optimize import brentq
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Ellipse, FancyArrowPatch
from matplotlib.colors import to_rgb
P=Path(__file__).resolve().parent
pi=np.pi
ink,crimson="#111111","#991F37"
black,white="#000000","#FFFFFF"
graphite,grey,guide,paper="#454545","#777777","#B4B4B4","#EBEBEB"
matplotlib.rcParams.update({'path.simplify':False, 'lines.solid_joinstyle':'round', 'lines.dash_capstyle':'butt'})
LAB=P
DATA=LAB/'results'
def directory(name):
    return P.parents[1]/'papers'/'magnetic-torus'/'figures'
plt.rcParams["lines.solid_capstyle"]="round"

def tag(ax,x,y,t,color=ink,size=10,ha='center'):
    """Text is set by the paper's TeX engine after the axes have settled."""
    f=ax.figure
    if not hasattr(f,'plate_text'):
        f.plate_text=[]
    f.plate_text.append((ax,(x,y),t,color,size,ha))

def save(f,name):
    # Typeset labels only. The paths, markers and fills stay vector artwork.
    opts=dict(dpi=720,metadata={'Title':name,'CreationDate':None})
    if not hasattr(f,'plate_text'):
        f.savefig(directory(name)/(name+'.pdf'),**opts)
        plt.close(f)
        return
    f.canvas.draw()
    width,height=72*f.get_size_inches()
    content=[r'\documentclass[11pt]{amsart}',
        r'\usepackage[T1]{fontenc}\usepackage[sc]{mathpazo}',
        r'\usepackage{amsmath,amssymb,graphicx,tikz}',
        rf'\usepackage[paperwidth={width:.6f}bp,paperheight={height:.6f}bp,margin=0pt]{{geometry}}',
        r'\pagestyle{empty}\setlength{\parindent}{0pt}\begin{document}',
        r'\noindent\begin{tikzpicture}[x=1bp,y=1bp,inner sep=0pt,outer sep=0pt]',
        rf'\path[use as bounding box] (0,0) rectangle ({width-0.02:.6f},{height-0.02:.6f});',
        rf'\node[overlay,anchor=south west] at (0,0) {{\includegraphics[width={width:.6f}bp]{{art.pdf}}}};']
    for ax,pt,t,col,size,ha in f.plate_text:
        x,y=ax.transData.transform(pt)*(72/f.dpi)
        anchor={'left':'west','right':'east','center':'center'}[ha]
        color=col.lstrip('#')
        content.append(rf'\definecolor{{lab}}{{HTML}}{{{color}}}')
        content.append(rf'\node[overlay,anchor={anchor},text=lab] at ({x:.5f},{y:.5f}) {{\fontsize{{{size}}}{{{size*1.15}}}\selectfont {t}}};')
    content.append(r'\end{tikzpicture}\end{document}')
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        f.savefig(d/'art.pdf',**opts)
        (d/'labels.tex').write_text('\n'.join(content)+'\n')
        p=subprocess.run(['tectonic','--only-cached','labels.tex'],cwd=work,capture_output=True,text=True)
        if p.returncode or 'warning:' in p.stderr:
            print(p.stdout,p.stderr,file=sys.stderr)
        p.check_returncode()
        (directory(name)/(name+'.pdf')).write_bytes((d/'labels.pdf').read_bytes())
    plt.close(f)

def clean(a,x0,x1,y0,y1):
    a.set_aspect('equal')
    a.set_xlim(x0,x1)
    a.set_ylim(y0,y1)
    a.axis("off")

def arrow(ax,p,q,color=ink,size=9,lw=.8):
    ax.add_patch(FancyArrowPatch(p,q,arrowstyle='-|>,head_length=.54,head_width=.216',mutation_scale=size,lw=lw,color=color,shrinkA=0,shrinkB=0,zorder=6))

M=9.
eps=.28
def psi(r,t):
    # Psi/(Ia), unit radius, normalized current 1, applied field -M.
    rho=1+r*np.cos(t)
    L=np.sqrt(r*r+4*rho)
    k=4*rho/(L*L)
    return L*((2-k)*ellipk(k)-2*ellipe(k))-.5*M*rho**2
def radius(v,t):
    a,b=.008,.35
    assert np.min(psi(a,t))>np.max(v) and np.max(psi(b,t))<np.min(v)
    for _ in range(41):
        c=(a+b)*.5
        inside=psi(c,t)>v
        a,b=np.where(inside,c,a),np.where(inside,b,c)
    assert np.max(abs(psi(c,t)-v))<2.e-10
    return c
def grad(x,j):
    d=lambda n:np.roll(x,-n,j)-np.roll(x,n,j)
    return (8*d(1)-d(2))*(x.shape[j]/(24*pi))
def pressure(r,t):
    """Pressure seen on the vacuum side, B^2/(8 pi), in Gaussian units."""
    x,z=1+r*np.cos(t),r*np.sin(t)
    d=np.sqrt((1+x)**2+z*z)
    h=4*x/d**2
    K,E=ellipk(h),ellipe(h)
    br=(2*z/(x*d))*(-K+(1+x*x+z*z)*E/r**2)
    bz=(2/d)*(K+(1-x*x-z*z)*E/r**2)-M
    return (br**2+bz**2)/(8*pi)

def check_pressure(n):
    # Evaluate 2 times the integral of the pressure over the swept annulus.
    t=np.arange(n)*2*pi/n
    a,b=radius(eps,t),radius(-eps,t)
    g,w=np.polynomial.legendre.leggauss(48)
    r=(a+b+(b-a)*g[:,None])/2
    c=2*pi*np.mean(np.sum(w[:,None]*r*pressure(r,t)*(b-a),axis=0))
    print("twice the integral of magnetic pressure over the annulus",c)
    for r,t in ((.1,.4),(.085,1.9),(.2,3.8)):
        x,z=1+r*np.cos(t),r*np.sin(t)
        den=lambda u:(r*r+4*x*np.sin(.5*u)**2)**1.5
        br=quad(lambda u:2*z*np.cos(u)/den(u),0,pi)[0]
        bz=quad(lambda u:2*(1-x*np.cos(u))/den(u),0,pi)[0]-M
        assert abs(pressure(r,t)-(br*br+bz*bz)/(8*pi))<1e-10

def values(n=320):
    check_pressure(n)
    u,t=np.meshgrid(2*pi*np.arange(n)/n,2*pi*np.arange(n)/n,indexing='ij')
    r=radius(eps*np.cos(u),t)
    rho=1+r*np.cos(t)
    v=4*pi*pi*np.mean(.5*r**2+r**3*np.cos(t)/3)
    print("sample resolution, radii, common volume",n,r.min(),r.max(),v)
    H=rho**2*(r*r+grad(r,1)**2)
    L=r*abs(grad(r,0))
    print("areas for 1, 2, 3, 5, 7, 9, 12, 24", [round(float(4*pi*pi*np.mean(np.sqrt(H+(m*L)**2))),8) for m in [1,2,3,5,7,9,12,24]])
    p=pressure(r,t)
    print("integrated pressure for 2, 7, 24", [float(4*pi*pi*np.mean(p*np.sqrt(H+(m*L)**2))) for m in (2,7,24)])
    print("pressure slope from the surface integral",4*pi*pi*np.mean(p*L))
    print('limiting area / m, by integration',4*pi*pi*np.mean(L))
    print('limiting area / m, by endpoints', 2*pi*np.mean(r[n//2,:]**2-r[0,:]**2))
    R,T=np.meshgrid(np.linspace(.008,.35,601),np.linspace(0,pi,601))
    der=(psi(R+1e-6,T)-psi(R-1e-6,T))*5e5
    print("largest sampled radial derivative",np.max(der))
    assert np.max(der)<0
    for h,tt in [(.02,.2),(.07,1.3),(.22,pi)]:
        rr=1+h*np.cos(tt)
        v=2*rr*quad(lambda s:np.cos(s)/np.sqrt(h*h+4*rr*np.sin(.5*s)**2),0,pi,epsabs=1e-12)[0]-.5*M*rr**2
        assert abs(psi(h,tt)-v)<1e-10
def raster(m,draw,az=0.28,slope=.65,w=1850):
    N= (1600 if not m else max(216,int(np.ceil(1800/m)))*m)
    nt=324
    p,t=np.meshgrid(2*pi*np.arange(N)/N,2*pi*np.arange(nt)/nt,indexing='ij')
    if not m:
        r=np.full_like(p,.277)
        p=.71+(2*pi-1.42)*p/(2*pi)
        az=-pi/2
    else:
        rr=radius(eps*np.cos(m*p[:N//m]),t[:N//m])
        r=np.tile(rr,(m,1))
    x=1+r*np.cos(t)
    X=np.stack([x*np.cos(p+az),x*np.sin(p+az),r*np.sin(t)],axis=-1)
    if m:normals=np.cross(grad(X,0),grad(X,1))
    else:normals=np.stack([np.cos(p+az)*np.cos(t),np.sin(p+az)*np.cos(t),np.sin(t)],axis=-1)
    normals/=np.linalg.norm(normals,axis=-1,keepdims=True)
    s=slope;c=np.sqrt(1-s*s)
    R=np.array([[1.,0.,0.],[0,s,c],[0,-c,s]])
    X=X@R.T
    normals=normals@R.T
    span=1.167 if m else 1.31
    h=int(w*(.762 if m else .667))
    return project(X,normals,p,t,draw,m,span,w,h)

def project(X,normals,p,t,draw,m,span,w,h):
    N,nt=p.shape
    scale=w/(2*span)
    X[:,:,0]=w*.5+X[:,:,0]*scale
    X[:,:,1]=h*.5-X[:,:,1]*scale
    Mx=np.concatenate([X,normals,p[...,None],t[...,None]],axis=-1)
    Mx=np.pad(Mx,((0,1),(0,1),(0,0)),mode='wrap')
    if m:Mx[-1,:,6]=2*pi
    else:
        Mx[-1]=Mx[0]
        Mx[-1,:,6]=2*pi-.71
        Mx[-1,:,0]=w-Mx[-1,:,0]
        Mx[-1,:,3]*=-1
    Mx[:,-1,7]=2*pi
    buf=np.zeros((h,w,6),np.float32)
    buf[:,:,0]=-4.
    draw(w,h,N+1,nt+1,Mx.ctypes.data,buf.ctypes.data)
    d,a,b,c,p,t=buf.transpose(2,0,1)
    clip=d>-3.


    # Paper, graphite and one spot colour. Diffuse and grazing light are
    # scalar so no blue or brown tint enters the illuminated surface.
    key=-.505*a+.733*b+.456*c
    bounce=.39*a-.78*b+.33*c
    spec=np.clip(-.295*a+.427*b+.854*c,0,1)**17
    diffuse=np.sqrt(np.clip(.438+.56*key,.008,1))
    value=.19+.738*diffuse+.113*spec+.103*np.clip(bounce,0,1)**4
    value+=.044*np.exp(-((b+.774)/.11)**2)
    value-=.073*(1-c.clip(0,1))**2
    # Short horizon search in image space. A neighbouring ridge shades the
    # trough it hides. Flat patches, open silhouettes and the page stay clean.
    occ=np.zeros_like(d)
    for dx,dy in [(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]:
        horizon=np.zeros_like(d)
        for k in (.008,.015,.025,.037,.052,.070,.091,.115,.141):
            sz=round(k*scale/np.hypot(dx,dy))
            dz=np.roll(d,(-dy*sz,-dx*sz),(0,1))-d
            align=(sz/scale)*(a*dx-b*dy)+c*dz
            horizon=np.maximum(horizon, np.where(dz>0,align/np.sqrt(dz*dz+k*k)*np.clip(1.-dz/.46,0,1),0))
        occ+=horizon
    value-=.116*gaussian_filter(occ,3.8)
    value=np.clip(value,.15,.995)
    rgb=np.repeat(value[...,None],3,axis=-1)
    def distance(k,shift=0):
        # A periodic distance avoids a seam in the meridian at phi=0.
        phase=k*p/(2*pi)+shift
        delta=np.minimum(phase%1.,1.-phase%1.)
        wrap=lambda q:(q+.5)%1.-.5
        ds=[]
        for j in (0,1):
            ds.append(.5*(wrap(np.roll(phase,-1,j)-phase)+wrap(phase-np.roll(phase,1,j))))
        return delta/np.clip(np.hypot(*ds),.00001,.038)
    def coat(col,alpha):
        rgb[:]+=np.clip(alpha,0,1)[...,None]*(np.array(to_rgb(col),np.float32)-rgb)
    scale=w/1600.
    # Restrained construction lines. Keep field lines clearly distinct.
    if m:
        freq={2:20,7:21,24:24}[m]
        dist=distance(m,.5)
    else:
        freq=24
        dist=distance(12)
    visible=np.clip(c*6,0,1)
    coat(ink,.52*np.clip(scale*1.93-distance(freq),0,1)*visible)
    coat(white,.72*np.clip(scale*(8.8 if m else 7.45)-dist,0,1)*visible)
    coat(crimson,np.clip(scale*(6.33 if m else 5.32)-dist,0,1))
    # Narrow black occlusion contours, including the hidden edge of each fold.
    fall=maximum_filter(d,7)-minimum_filter(d,7)
    coat(ink,.97*np.clip((fall-.105)/.07,0,1))
    # Let the edge of the material carry more weight than the ruling.
    border=clip & ~minimum_filter(clip,11 if m else 13)
    coat(ink,.98*border)
    rgb[~clip]=1
    return (np.clip(rgb,0,1)*255+.5).astype('uint8')

def film():
    with tempfile.TemporaryDirectory() as work:
        lib=Path(work)/'draw.so'
        subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(P/'mesh.cpp'),'-o',str(lib)],check=True)
        draw=ctypes.CDLL(str(lib)).draw
        draw.restype=None
        draw.argtypes=[ctypes.c_int]*4+[ctypes.c_void_p]*2
        fig=plt.figure(figsize=(6.15,1.55))
        for i,m in enumerate([2,7,24]):
            ax=fig.add_axes((i/3.,0,1/3.,1))
            ax.imshow(raster(m,draw,.23,.665,1620),interpolation='lanczos')
            ax.axis("off")
        save(fig,'gallery')
        solenoid(draw)


def dot(a,x,y,col=ink,s=19,shape='o',edge=white,weight=.62,z=10):
    a.scatter(x,y,s=s,marker=shape,facecolor=col,edgecolor=edge,linewidth=weight,zorder=z,clip_on=False)

def line(a,x,y,col=ink,w=.75,z=3,ds=None):
    a.plot(x,y,color=col,lw=w,zorder=z,linestyle=ds or '-')

def leader(a,points,col=ink):
    x,y=zip(*points)
    line(a,x,y,white,1.75,7)
    line(a,x,y,col,.57,8)

def sheet(h):
    f=plt.figure(figsize=(6.15,h))
    a=f.add_axes([0,0,1,1])
    clean(a,0,6.15*72,0,h*72)
    return f,a

def guide_line(a,x1,y1,x2,y2,c=guide,dash=(0,(3,3)),w=.42):
    line(a,[x1,x2],[y1,y2],c,w,1,dash)

def crimson_dot(a,x,y):
    dot(a,x,y,crimson,28,weight=.78)

def stroke(a,x,y,col,width=1.36,ds=None):
    line(a,x,y,white,width+1.12,4,ds)
    line(a,x,y,col,width,5,ds)

def solenoid(draw):
    f=plt.figure(figsize=(6.15,1.98))
    a=f.add_axes([.0,.008,.473,.948])
    s=.565;c=np.sqrt(1-s*s)
    im=raster(0,draw,0,s,2190)
    a.imshow(im,extent=(-1.31,1.31,-.874,.874),interpolation='lanczos')
    a.axis("off")
    t=np.linspace(0,2*pi,601)
    def proj(q,v):
        x=(1+.277*np.cos(v))*np.cos(q)
        y=(1+.277*np.cos(v))*np.sin(q)*s+c*.277*np.sin(v)
        return x,y
    for side in (-1,1):
        q=-pi/2+side*.71
        X,Y=proj(q,t)
        a.fill(X,Y,facecolor=white,edgecolor=black,lw=.92,zorder=3)
        x,y=np.cos(q),s*np.sin(q)
        dot(a,x,y,white,92,edge=black,weight=.94,z=5)
        if side==-1:
            dot(a,x,y,black,13,weight=0)
        else:
            for d in (-1,1):
                line(a,[x-.042,x+.042],[y-.042*d,y+.042*d],black,.97,7)
    for q in (0,-pi):
        x,y=proj(q,np.linspace(pi,0,601))
        stroke(a,x,y,crimson,1.14)
        arrow(a,(x[280],y[280]),(x[337],y[337]),crimson,12,1.05)
    for side in (-1,1):
        line(a,[side*.126,side*.546],[-.43,-.43],ink,.6,7)
        leader(a,[(side*.126,.074),(side*.478,.074),(side*.824,.196)],crimson)
    tag(a,0,-.433,r'$\mathbf{B}$',black,12.5)
    tag(a,0,.074,r'$\mathbf{K}$',crimson,12.5)
    b=f.add_axes((.504,.006,.492,.988))
    clean(b,-.245,3.87,-1.198,1.17)
    x1=1.88+1.265*np.cos(t)
    z1=.539*np.sin(t)
    x2=2.014+.716*np.cos(t)+.166*np.sin(2*t)
    z2=.834*np.sin(t)-.044*np.cos(t)
    # Flat, precomposed greys keep the common region readable in print.
    d1=b.fill(x1,z1,facecolor='#ECECEC',edgecolor='none')[0]
    b.fill(x2,z2,facecolor='#E2E2E2',edgecolor='none')
    d12=b.fill(x2,z2,facecolor='#CACACA',edgecolor='none')[0]
    d12.set_clip_path(d1)
    arrow(b,(0,-.991),(0,1.047),ink,8,.66)
    arrow(b,(-.132,0),(3.72,0),ink,8,.66)
    tag(b,-.157,.914,'$z$',size=11.2)
    tag(b,3.604,-.156,r'$\varpi$',size=11.4)
    line(b,x1,z1,black,1.05,7)
    line(b,x2,z2,crimson,1.32,7)
    b.add_patch(Ellipse((1.967,.004),.722,.492,facecolor=white,edgecolor=graphite,lw=.75,zorder=8))
    tag(b,1.967,.004,'$U$',black,11.8)
    for X,Z,j,txt,where,via,clr in [(x1,z1,42,'$D_1$',(3.355,.694),(3.212,.589),ink),
                                   (x2,z2,406,'$D_2$',(1.039,-.901),(1.207,-.828),crimson)]:
        leader(b,[(X[j],Z[j]),via],clr)
        dot(b,X[j],Z[j],clr,13)
        tag(b,*where,txt,color=clr,size=11.35)
    from matplotlib.path import Path as Curve
    for X,Z in [(x1,z1),(x2,z2)]:
        assert Curve(np.c_[X,Z]).contains_points(np.c_[1.967+.361*np.cos(t),.004+.246*np.sin(t)]).all()
    save(f,'solenoid')

def hole():
    """The aperture and the signed flux along one angular period."""
    f,a=sheet(1.81)
    p=np.linspace(0,2*pi,2801)
    g=eps*np.cos(7*p)
    x=1-radius(g,pi)
    y=1+radius(g,0.)
    X,Y,S=61.,64.2,51.
    a.fill(X+S*y*np.cos(p),Y+S*y*np.sin(p),facecolor=paper,edgecolor=ink,lw=.97)
    Xp,Yp=X+S*x*np.cos(p),Y+S*x*np.sin(p)
    a.fill(Xp,Yp,facecolor=white,edgecolor='none')
    tints=('#E9E9E9','#CBCBCB','#E9E9E9')
    for j,col in enumerate(tints):
        i,k=[(0,100),(100,300),(300,400)][j]
        a.fill(np.r_[X,Xp[i:k+1]],np.r_[Y,Yp[i:k+1]],color=col,zorder=2,lw=0)
    for i in [100,300]:
        line(a,[X,Xp[i]],[Y,Yp[i]],white,.86,2.1)
    line(a,Xp,Yp,ink,.88)
    for i,k,col in [(0,100,crimson),(100,300,ink),(300,400,crimson)]:
        line(a,Xp[i:k+1],Yp[i:k+1],col,1.67,5)
    for i,R in ((0,67.1),(200,72),(400,69)):
        col=ink if i==200 else crimson
        line(a,[X,X+R*np.cos(p[i])],[Y,Y+R*np.sin(p[i])],col,.67,3,(0,(3,1.6)) if i==200 else '-')
        dot(a,Xp[i],Yp[i],col,27,weight=.72)
    dot(a,X,Y,black,15)
    tag(a,51,47.5,r'$\Sigma_7$',ink,12.4)
    tag(a,135,64.2,r'$0$',crimson,10.6)
    tag(a,139.5,98,r'$\frac{\pi}{7}$',black,10.6)
    tag(a,118.6,119.7,r'$\frac{2\pi}{7}$',crimson,10.6)
    # Use the same signed mapping in both panels.
    x0,x1,y0,H=190,409,63.8,40.5
    v=np.linspace(0,1,601)
    xp,yp=x0+(x1-x0)*v,y0+H*np.cos(2*pi*v)
    for (i,k,col),shade in zip([(0,150,crimson),(150,450,ink),(450,600,crimson)],tints):
        a.fill_between(xp[i:k+1],y0,yp[i:k+1],color=shade,lw=0,zorder=1.5)
        line(a,xp[i:k+1],yp[i:k+1],col,1.48,7)
    guide_line(a,x1,y0,x1,y0+H,grey)
    for yy in (y0+H,y0-H):
        guide_line(a,x0,yy,x1,yy)
    arrow(a,(x0-6,y0),(433,y0),black,8.5,.71)
    arrow(a,(x0,11),(x0,122),black,8.5,.71)
    for i in (0,300,600):
        dot(a,xp[i],yp[i],ink if i==300 else crimson,26,weight=.72)
    mid=(x0+x1)/2
    tag(a,mid,119.4,r'$f_7(\phi)=\epsilon\cos 7\phi$',size=11.6)
    tag(a,175.5,y0+H,r'$+\epsilon$',crimson,10.65)
    tag(a,175.5,y0-H,r'$-\epsilon$',ink,10.65)
    tag(a,432,y0+10,r'$\phi$',size=11.3)
    tag(a,181.6,y0-10,r'$0$',crimson,10.4)
    line(a,[mid,mid],[y0-2.6,y0+2.6],ink,.6,6)
    tag(a,mid,y0+11,r'$\frac{\pi}{7}$',black,10.7)
    tag(a,x1,y0-12,r'$\frac{2\pi}{7}$',crimson,10.7)
    for j in (x0+19,x1-19):tag(a,j,y0+16,r'$+$',crimson,12.7)
    tag(a,mid,y0-19,r'$-$',black,12.8)
    save(f,'flux')

def area():
    f,a=sheet(1.84)
    t=np.linspace(0,2*pi,961)
    def section(h):
        r=radius(h,t)
        return 121+281*r*np.cos(t),64+281*r*np.sin(t)
    for h,col,rim in [(-eps,'#DFDFDF',ink),(eps,white,crimson)]:
        x,z=section(h)
        a.fill(x,z,facecolor=col,edgecolor=rim,lw=1.11 if h<0 else 1.24,zorder=3)
    dot(a,121,64,black,20)
    tag(a,50,64,r'$\mathcal{A}$',black,13.2)
    for sign in (-1,1):
        angle=pi-sign*.38
        radii=np.array([radius(-eps,angle),radius(eps,angle)])
        d=(radii[1]-radii[0])*.145
        rs=radii+[d,-d]
        if sign==-1:rs=rs[::-1]
        q1,q2=np.array([121+281*rs*np.cos(angle),64+281*rs*np.sin(angle)]).T
        arrow(a,q1,q2,ink,9.5,.86)
    for h,j,lab,tip,base,col in [
           (-eps,389,r'$-\epsilon$',(27,116.8),(36,111),ink),
           (eps,180,r'$+\epsilon$',(149,116.8),(145,110),crimson)]:
        X,Z=section(h)
        leader(a,[(X[j],Z[j]),base],col)
        dot(a,X[j],Z[j],col,15)
        tag(a,*tip,lab,col,10.8)
    tag(a,84.5,9.8,r'$|\mathcal{A}|\simeq 0.06132$',size=10.6)
    n=384
    u,t=np.meshgrid(2*pi*np.arange(n)/n,2*pi*np.arange(n)/n,indexing='ij')
    r=radius(eps*np.cos(u),t)
    rho=1+r*np.cos(t)
    H=rho**2*(r*r+grad(r,1)**2)
    L=r*abs(grad(r,0))
    ms=np.arange(1,161)
    S=np.array([4*pi*pi*np.mean(np.sqrt(H+(m*L)**2)) for m in ms])
    C=2*pi*np.mean(r[n//2,:]**2-r[0,:]**2)
    assert np.all(np.diff(S)>0) and np.all(S>C*ms)
    X=lambda v: 191+1.40*v
    Y=lambda v: 20.25+4.66*v
    for y in [5,10,15,20]:
        guide_line(a,X(0),Y(y),X(160),Y(y))
        tag(a,X(0)-7.2,Y(y),'$%s$'%y,graphite,10.05,'right')
    for x in [0,40,80,120,160]:
        line(a,[X(x)]*2,[Y(0)-2.5,Y(0)],ink,.66)
        tag(a,X(x),9.2,'$%s$'%x,graphite,10)
    arrow(a,(X(0),Y(0)),(437,Y(0)),black,8.5,.7)
    arrow(a,(X(0),Y(0)),(X(0),126),black,8.5,.7)
    line(a,X(np.array([0,160])),Y(np.array([0,160*C])),graphite,.98,3,(0,(5,3.2)))
    stroke(a,X(ms),Y(S),crimson,1.51)
    guide_line(a,X(24),Y(0),X(24),Y(S[23]),grey)
    crimson_dot(a,X(24),Y(S[23]))
    tag(a,X(24),Y(S[23])+12,r'$S_{24}$',crimson,10.75)
    tag(a,X(84),Y(17.2),r'$S_m$',crimson,11.9)
    leader(a,[(X(92),Y(16.1)),(X(101),Y(S[100])+.8)],crimson)
    tag(a,X(121),Y(7.7),r'$2m\,|\mathcal A|$',graphite,11.2)
    leader(a,[(X(115),Y(9.3)),(X(108),Y(108*C)-.8)],graphite)
    tag(a,434,9.4,r'$m$',size=11.3)
    save(f,'area')

def traces():
    tm=np.loadtxt(LAB/'measurements'/'olsen-fig1.csv',skiprows=1,delimiter=',')
    def bz(x):
        h=4*x/(1+x)**2
        return 2*(ellipk(h)/(1+x)+ellipe(h)/(1-x))-9
    end=1-radius(eps,pi)
    root=brentq(bz,0,.65)
    f,a=sheet(1.58)
    for i,x0 in enumerate([29.5,253.5]):
        maxx=[3,end][i]
        X=lambda u: x0+174*u/maxx
        Y=lambda h: 78.9+5.73*h
        line(a,[x0,x0],[Y(-10),Y(3.1)],black,.72)
        line(a,[x0,X(maxx)],[Y(0)]*2,ink,.74)
        guide_line(a,X(maxx),Y(0),X(maxx),Y(-10))
        for h in (0,-5,-10):
            if h:guide_line(a,x0,Y(h),X(maxx),Y(h))
            line(a,[x0-2.45,x0],[Y(h)]*2,graphite,.64)
            tag(a,x0-5.8,Y(h),'$%d$'%h,graphite,9.8,'right')
        ticks=[(1,'1'),(2,'2'),(3,'3')] if i==0 else [(.3,'0.30'),(.6,'0.60'),(.85,'0.85')]
        for v,s in ticks:
            line(a,[X(v),X(v)],[Y(-10)-2.5,Y(-10)],graphite,.62)
            tag(a,X(v),9.2,'$'+s+'$',graphite,9.8)
        tag(a,x0,104.1,[r'$B^{\hat z}\;(\mathrm{mT})$',r'$-B^{\hat z}$'][i],black,10.8,'left')
        tag(a,X(maxx),104.1,[r'Olsen et al.',r'Torus at $\phi=0$'][i],black,10.5,'right')
        tag(a,x0,9.2,[r'$r\;(\mathrm{mm})$',r'$\varpi$'][i],black,10.45,'left')
        if i==0:
            # Thin join for the 13 rounded samples. The ring marks the zero
            # from the full digitization, independently of the rounded rows.
            line(a,X(tm[:,0]),Y(tm[:,1]),grey,.86,4)
            dot(a,X(tm[:,0]),Y(tm[:,1]),ink,17.4,weight=.65)
            xcross=X(2.389)
        else:
            r=np.linspace(0,end,512)
            line(a,X(r),Y(-bz(r)),ink,1.34,4)
            xcross=X(root)
        leader(a,[(xcross-2,Y(0)-2.15),(xcross-16,Y(0)-15.3),(xcross-24,Y(0)-15.3)],crimson)
        tag(a,xcross-27.5,Y(0)-15.3,['$2.39$','$0.610$'][i],crimson,10.85,'right')
        dot(a,xcross,Y(0),white,25,edge=crimson,weight=1.2,z=11)
    save(f,'reversal')

def probes():
    f,a=sheet(1.79)
    t=np.linspace(-.604,.604,301)
    X=lambda v:25.5+68*v
    Z=lambda v:64.5+68*v
    line(a,X(1.5*np.cos(t)),Z(1.5*np.sin(t)),grey,.81,1,(0,(3.4,2.4)))
    t=np.linspace(0,2*pi,601)
    R=radius(.28,t)
    a.fill(X(1+R*np.cos(t)),Z(R*np.sin(t)),facecolor='#DDDDDD',edgecolor=black,lw=1,zorder=7)
    xp=X(np.sqrt(2.))
    guide_line(a,xp,Z(-.5),xp,Z(.5),grey)
    for side in (-1,1):
        y=Z(side*.5)
        guide_line(a,X(0),y,xp,y)
        line(a,[X(0)-2.5,X(0)],[y]*2,graphite,.65)
        crimson_dot(a,xp,y)
        tag(a,xp+10.2,y,'$P_+$' if side>0 else '$P_-$',crimson,11.65,'left')
        tag(a,X(0)-6.4,y,r'$\frac{1}{2}$' if side>0 else r'$-\frac{1}{2}$',size=10.6,ha='right')
    arrow(a,(X(0),Z(-.81)),(X(0),Z(.828)),ink,8.5,.71)
    arrow(a,(X(0),Z(0)),(X(2.015),Z(0)),ink,8.5,.71)
    tag(a,16,115.9,'$z$',size=11.2)
    tag(a,160.2,54.1,'$x$',size=11.25)
    line(a,[xp,xp],[Z(0),Z(0)-2.6],ink,.6,6)
    tag(a,xp-8.3,Z(0)-12.3,r'$\sqrt 2$',size=10.4)
    arrow(a,(X(.29),Z(.232)),(X(.777),Z(.232)),black,9.7,1.22)
    tag(a,X(.532),Z(.385),r'$\mathbf b$',black,11.8)
    tag(a,X(.972),Z(0),'$K$',ink,9.85)
    raw=np.genfromtxt(DATA/'position.csv',names=True,dtype=None,encoding='utf-8',delimiter=',')
    raw=raw[raw['shift_axis']=='x']
    A=lambda d:300.7+30.3*d
    D=lambda v:22+7.13*(v+33)
    for v in [-32,-28,-24]:
        guide_line(a,A(-3),D(v),A(3),D(v))
        line(a,[A(-3)-2.4,A(-3)],[D(v)]*2,graphite,.61)
        tag(a,A(-3)-6,D(v),'$%s$'%v,graphite,9.95,'right')
    guide_line(a,A(0),D(-33),A(0),D(-21.18),grey)
    line(a,[A(-3)]*2,[D(-33),D(-21.1)],ink,.72)
    line(a,[A(-3),A(3)],[D(-33)]*2,ink,.72)
    tag(a,A(-3),117,r'$D\;(\mu\mathrm T)$',black,10.8,'left')
    for v in [-3,-2,-1,0,1,2,3]:
        line(a,[A(v),A(v)],[D(-33),D(-33)-2.7],ink,.59)
        tag(a,A(v),9.8,'$%+d$'%v if v else '$0$',graphite,9.7)
    tag(a,422.3,9.8,r'$\delta x\;(\%)$',size=10.3)
    for m,c,style,w in [(2,ink,None,1.28),(7,graphite,(0,(4.5,2.5)),1.24),(24,crimson,None,1.46)]:
        sel=raw[(raw['m']==m)&(np.abs(raw['displacement'])<.03001)]
        u,v=100*sel['displacement'],1000*sel['half_difference']
        line(a,A(u),D(v),c,w,5,style)
        dot(a,A(0),D(v[np.argmin(abs(u))]),c,26,weight=.78)
        dy={2:0,7:1.75,24:-2.0}[m]
        tag(a,A(3)+6.65,D(v[-1])+dy,'$m=%d$'%m,c,10.55,'left')
    save(f,'probes')

def waves():
    """The upper and lower scale marks are separated by the printed unit.
    Periodic spline through all 336 samples, with 42 raw values picked out.
    """
    from scipy.interpolate import CubicSpline
    d=np.loadtxt(DATA/'residual_scan.csv',delimiter=',',skiprows=1)
    f,a=sheet(2.92)
    p=np.linspace(0,2*pi,4033)
    x0,x1=123.,430.2
    tickpos=np.linspace(x0,x1,5)
    for x in tickpos:
        guide_line(a,x,20,x,199.0,guide,dash=(0,(3,3)),w=.42)
    for j,m in enumerate((2,7,24)):
        y=176.65-62.85*j
        x=31.5
        R=24.8
        r=1-radius(.28*np.cos(m*p),pi)
        s=1+radius(.28*np.cos(m*p),0)
        a.fill(x+R*s*np.cos(p),y+R*s*np.sin(p),facecolor='#E1E1E1',edgecolor=black,lw=.86)
        a.fill(x+R*r*np.cos(p),y+R*r*np.sin(p),facecolor=white,edgecolor=ink,lw=.80)
        tag(a,x,y,'$%d$'%m,black,11.9)
        # One scale bar per row, in the same units as its caption.
        H=26.5
        unit=[5,1.25,1.5][j]
        Y=np.r_[d[:,j+1],d[0,j+1]]*(1000 if j==2 else 1)/unit
        turns=np.r_[d[:,0]/(2*pi),1]
        assert len(turns)==337 and abs(Y).max()<1
        line(a,[x0,x1],[y,y],'#AAAAAA',.49,2)
        line(a,[112.3,112.3],[y,y+H],ink,.85)
        for t in (0,H):line(a,[109.1,115.5],[y+t,y+t],black,.8)
        tag(a,104.8,y+H*.5,[r'$5\,\mu\mathrm T$',r'$1.25\,\mu\mathrm T$',r'$1.5\,\mathrm{nT}$'][j],ink,10.05,'right')
        spline=CubicSpline(turns,Y,bc_type='periodic')
        tx=np.linspace(0,1,336*10+1)
        assert np.max(abs(spline(tx)[::10]-Y))<1e-10
        line(a,x0+tx*(x1-x0),y+H*spline(tx),ink,.84 if j==2 else .96,4)
        sample=slice(0,-1,8)
        assert len(Y[sample])==42
        dot(a,x0+turns[sample]*(x1-x0),y+H*Y[sample],crimson,12.9,weight=.53)
    for x,lab in zip(tickpos,['0',r'\frac{\pi}{2}',r'\pi',r'\frac{3\pi}{2}',r'2\pi']):
        tag(a,x,10.1,'$'+lab+'$',black,10.3)
    save(f,'scan')

def return_flux():
    """Probe the open aperture along phi=0 in the horizontal plane."""
    def bz(x):
        h=4*x/(1+x)**2
        return 2*(ellipk(h)/(1+x)+ellipe(h)/(1-x))-M
    r0=brentq(bz,0,.65,xtol=1e-14)
    # Integrate Bz on the aperture, independently of the Stokes evaluation.
    down=2*pi*quad(lambda x:-x*bz(x),0,r0,epsabs=2e-13)[0]
    def up_per_radian(u):
        X=1-float(radius(eps*np.cos(u),pi))
        return quad(lambda x:x*bz(x),r0,X,epsabs=2e-13)[0]
    up=quad(up_per_radian,0,2*pi,epsabs=2e-12,epsrel=2e-12)[0]
    assert abs(down-up)<1e-10
    assert abs(down+2*pi*psi(1-r0,pi))<1e-11
    for x in [0.,.45,r0,.75,.85]:
        direct=quad(lambda u:(1-x*np.cos(u))/(1+x*x-2*x*np.cos(u))**1.5,0,2*pi,epsabs=1e-12)[0]-M
        assert abs(bz(x)-direct)<5e-12
    print("Bz at centre, Bz at reversal, reversal radius", bz(0),bz(r0),r0)
    print("down and up flux magnitudes from direct quadrature",down,up)
    print("Bz at z=sqrt(3) on axis",2*pi/(1+3)**1.5-M)

if __name__=="__main__":
    return_flux()
    print("M and epsilon",M,eps)
    values(384)
    values(768)
    film()
    hole()
    area()
    probes()
    waves()
    traces()

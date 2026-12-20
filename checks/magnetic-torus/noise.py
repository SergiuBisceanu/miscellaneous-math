"""Identify one of three registered shapes, in a stipulated sensor model.
Templates and truth come from different surface quadratures. Values in µT for b=1 mT.
"""
import numpy as np
from experiment import OUT, write
from scipy.special import ndtr
SEED=398147
NSIM=12000
modes=np.array([2,7,24])
def features(file):
    d=np.loadtxt(OUT/(file+'.csv'),skiprows=1,usecols=(5,6,7),delimiter=',')
    if len(d)==336: return np.ascontiguousarray(d[::8].T*1000.)
    if len(d)==2: return ((d[0]-d[1])/2*1000.)[:,None]
    return np.ascontiguousarray(500.*(d.reshape(12,48,3)[6:]-d.reshape(12,48,3)[:6][::-1]).reshape(-1,3).T)

def main():
    rng=np.random.default_rng(SEED)
    errors=[0,.1,.25,.5,1,1.5,2,3,5,8,10]
    rows=[]
    for file in ('two_probes','sphere_maps','latitude'):
        T=features(file)
        true=features('alternate_maps' if file=='sphere_maps' else 'alternate_'+file)
        for fit in ([False] if file=='two_probes' else [False, True]):
            # Independent N(0,sigma^2) at each raw site. Half difference has variance sigma^2/2.
            methods='fit_positive_scale' if fit else 'known_scale'
            print(file,methods,flush=True)
            L=np.linalg.norm(T,axis=1)
            for i,mu in enumerate(true):
                nuisance=rng.normal(size=(NSIM,len(mu)))/np.sqrt(2)
                score=nuisance@T.T
                for sigma in errors:
                    proj=mu@T.T+sigma*score
                    # Nearest response in Euclidean distance. For a fitted nonnegative
                    # scale, the residual order is that of positive projection / norm.
                    obj=proj/L if fit else proj-.5*L**2
                    pred=np.argmax(obj,axis=1)
                    if fit:
                        tied=obj.max(1)<=0
                        pred[tied]=rng.integers(3,size=tied.sum())
                    counts=np.bincount(pred,minlength=3)
                    rows.append([file,methods,sigma,modes[i],*counts,counts[i]/NSIM])
            for sigma in errors:
                subset=[s[-1] for s in rows if s[0]==file and s[1]==methods and s[2]==sigma]
                print(sigma, np.round(subset,5), np.round(np.mean(subset),6))
    angular(rows,rng)
    write('noise','placement template sigma_uT true_m assigned_2 assigned_7 assigned_24 accuracy',rows)
    # Exact two-template check at equal priors in the matched calibrated model.
    pair=features('two_probes')[:,0]
    diff=abs(pair[1]-pair[2])
    raw95=diff/(np.sqrt(2)*1.6448536269514722)
    print('7 vs 24: pair gap, 95% raw noise threshold', diff,raw95)
    print('Check analytic, simulated at sigma=1 (matched templates):')
    y=rng.normal(size=100000)/np.sqrt(2)
    yhat=np.mean(y<diff/2)
    p=ndtr(diff/np.sqrt(2))
    print(p,yhat)
    assert abs(p-yhat)<.006
    # Position tolerance, with fixed nominal templates and no readout noise.
    q=np.genfromtxt(OUT/'position.csv',delimiter=',',names=True,dtype=None,encoding='utf-8')
    record=[]
    for axis in 'xyz':
        v=q[q['shift_axis']==axis]
        z=1000*v['half_difference'].reshape(-1,3)
        disp=v['displacement'][::3]
        classes=np.argmin(abs(z[:,:,None]-pair[None,None,:]),axis=2)
        assert np.all(classes[np.argmin(abs(disp))]==np.arange(3))
        for j,m in enumerate(modes):
            d=z[:,j]-pair[j]
            wrong=classes[:,j]!=j
            record.append([axis,m,np.max(abs(d[abs(disp)<.010001])),
                     np.min(abs(disp[wrong])) if wrong.any() else ''])
    write('position_summary','axis m max_abs_bias_uT_for_1pct first_abs_displacement_misclassified',record)
    print(record)

def angular(rows,rng):
    # The lower probe has the negative reading. At each angle D=top
    # for the zero-period solution, with noise from both readings.
    T=features('latitude')
    true=features('alternate_latitude')
    n=42
    data=[]
    for grid,M in [('fine',T),('alternate',true)]:
        C=np.fft.rfft(M,axis=1)*2/n
        for i,m in enumerate(modes):
            for k in range(1,21):
                data.append([grid,m,k,C[i,k].real,C[i,k].imag,abs(C[i,k])])
        print('angular amplitudes, k=3 and 8',grid,np.abs(C[:,[3,8]]))
        assert np.max(abs(C[[0,1,2,2],[8,3,3,8]]))<1e-10
    write('harmonics','grid m k real_uT imag_uT modulus_uT',data)
    modesel=np.exp(-2j*np.pi*np.outer(np.arange(n),[3,8])/n)*(2/n)
    H=np.abs(T@modesel)
    for i,mu in enumerate(true):
        noise=rng.normal(size=(NSIM,n))/np.sqrt(2)
        for sigma in [0,.1,.25,.5,1,1.5,2,3,5,8,10]:
            obs=np.abs(mu@modesel+sigma*(noise@modesel))
            pred=np.argmin(((obs[:,None,:]-H[None,:,:])**2).sum(2),axis=1)
            counts=np.bincount(pred,minlength=3)
            rows.append(['latitude','two_harmonics',sigma,modes[i],*counts,counts[i]/NSIM])
            if sigma==1: print('harmonic test sigma=1',modes[i],counts)

if __name__=='__main__':
    main()

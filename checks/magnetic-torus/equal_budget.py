"""Matched comparisons, using the same shifts and noise as offset.py.
The noise of a half-difference has variance sigma**2 / 2. At a fixed
pair use all 42 independent draws, sharing the scan's rigid misalignment.
"""
import numpy as np
from scipy.special import ndtr
from experiment import OUT, GEOM, write
from noise import NSIM, features

def main():
    raw = np.genfromtxt(OUT/'offset_maps.csv', names=True, delimiter=',')
    old = np.genfromtxt(OUT/'offset_trials.csv', names=True, delimiter=',',
                        dtype=None, encoding='utf-8')
    maps = raw['D_uT'].reshape(3,41,42)
    assert np.array_equal(raw['j'].reshape(3,41,42), np.broadcast_to(np.arange(42),maps.shape))
    np.testing.assert_allclose(raw['common_dx'].reshape(3,41,42)[:,:,0],np.tile(np.linspace(-.02,.02,41),(3,1)))
    assert np.array_equal(raw['m'].reshape(3,41,42)[:,0,0],list(GEOM))
    rng = np.random.default_rng(90714)
    T = features('latitude')
    out = []
    for sigma in [0,.5,1,2]:
        for dx in [0.,.01,.02]:
            errors = np.zeros(3,dtype=int)
            for i,m in enumerate(GEOM):
                k = round(1000*dx)
                idx = rng.integers(20-k,21+k,size=NSIM)
                noise = rng.standard_normal((NSIM,42))*sigma/np.sqrt(2)
                signal = maps[i,idx]
                for h,(method,obs,temp) in enumerate((
                        ('pair', signal[:,:1]+noise[:,:1], T[:,:1]),
                        ('repeat', signal[:,:1]+noise.mean(1,keepdims=True), T[:,:1]),
                        ('all', signal+noise, T))):
                    label = np.argmax(obs@temp.T-.5*np.sum(temp**2,axis=1),axis=1)
                    counts = np.bincount(label,minlength=3)
                    if method != 'repeat':
                        hit = (old['sigma_uT']==sigma)&(old['max_common_dx']==dx)&(old['true_m']==m)&(old['method']==method)
                        assert [old[f'assigned_{a}'][hit].item() for a in GEOM]==list(counts)
                    errors[h] += NSIM-counts[i]
            out.append([sigma,dx,3*NSIM,*errors])
            if sigma==1: print('max shift',dx,'errors',errors)
    write('equal_budget','sigma_uT max_common_dx trials one_pair_errors repeat42_errors scan42_errors',out)
    # Check repeats by integrating the 1-D normal between midpoint thresholds.
    hi,lo = (T[:-1,0]+T[1:,0])/2
    z = maps[:,:,0]*np.sqrt(84)
    p = (ndtr(z[0]-hi*np.sqrt(84))+ndtr(hi*np.sqrt(84)-z[1])
         -ndtr(lo*np.sqrt(84)-z[1])+ndtr(lo*np.sqrt(84)-z[2]))/3
    print('Repeat accuracy at sigma=1, averaged over 41 offsets:',p.mean())
    assert abs(p.mean()-.8619)<.0001

if __name__=='__main__': main()

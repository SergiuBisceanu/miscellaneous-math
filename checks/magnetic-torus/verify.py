"""Recheck the numerical claims in the report from generated CSVs."""
from pathlib import Path
import numpy as np
from statistics import NormalDist

directory=Path(__file__).resolve().parent
def read(name,sub='results'):
    return np.genfromtxt(directory/sub/(name+'.csv'),names=True,dtype=None,encoding='utf-8',delimiter=',')
def close(a,b,tol):
    np.testing.assert_allclose(a,b,rtol=0,atol=tol)

axial=read('axial_refinement','axial')
assert axial['max_abs_Bz_error'][axial['n_theta']==256].max()<1.e-11
both=read('both_drives')
close(both['axial_upper_uT'],-1040.24419,.0001)
close(both['axial_upper_uT'],both['axial_lower_uT'],1e-8)
D=both['horizontal_upper_uT'][both['j']==0]
close(D,[-23.56112,-29.17013,-30.75141],.0001)
gap=D[1]-D[2]
close(gap,1.58128,1.e-4)
close(gap/(np.sqrt(2)*NormalDist().inv_cdf(.95)),.680,.0005)
dist=read('distance')
close(1000*np.diff(dist['half_difference'][dist['R']==3.])[1],-.05956,.0001)
ctrl=read('sphere_control')
assert ctrl[-1]['max_abs_Bz_error']<1.22e-6
cv=read('refinement')
assert max(cv['max_map_change_vs_previous'][cv['grid']=='fine'])<5e-7
for k in ('staggered_rms','dense_rms'):
    close(1e3*read('contrasts')[k],[2.219,2.312,.558],.0005)
amps=read('harmonics')
for k,exact in ((3,[4.0002,0,0]),(8,[0,.80682,0])):
    close(amps['modulus_uT'][(amps['grid']=='fine')&(amps['k']==k)],exact,.0001)
pos=read('position_summary')
close(pos['max_abs_bias_uT_for_1pct'][pos['axis']=='x'],[.49,.63,.69],.005)
close(pos['first_abs_displacement_misclassified'][2],.0115,1.e-10)
r=read('noise')
for place,method,acc in [('two_probes','known_scale',[91.2,79.2,58.2]),
                         ('sphere_maps','known_scale',[100,99.9,92.2]),
                         ('latitude','known_scale',[99.96,96.5,82.5]),
                         ('latitude','fit_positive_scale',[99.86,94.7,80.3]),
                         ('latitude','two_harmonics',[98.8,84.1,67.6])]:
    hit=(r['placement']==place)&(r['template']==method)
    close([r['accuracy'][hit&(r['sigma_uT']==s)].mean()*100 for s in (1,2,5)],acc,.051)
off=read('offset_trials')
for meth,expected in [('pair',5715),('all',18)]:
    hit=(off['max_common_dx']==.02)&(off['sigma_uT']==1)&(off['method']==meth)
    errors=round(36000*(1-off['accuracy'][hit].mean()))
    print('2% offset, 1 microtesla,',meth,errors,'errors in 36000')
    assert abs(errors-expected)<=1
print('Numerical checks passed.')

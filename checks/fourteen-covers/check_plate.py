"""Audit the actual TikZ coordinates by an independent complex construction."""
from pathlib import Path
from math import dist, sqrt, cos, sin, radians, pi
from cmath import exp, phase
from itertools import combinations
from collections import Counter
import re

s = Path(__file__).with_name('plate.tex').read_text()
assert s.count('rotate=-12.0') == 2
xy = r'\((-?[0-9.]+),(-?[0-9.]+)\)'
src = [(float(x), float(y)) for x,y in re.findall(xy + r' circle \(1.22pt\)', s)]
tgt = [(float(x), float(y)) for x,y in re.findall(r'coordinate \(v\d+\) at ' + xy, s)]
poles = [(float(x), float(y)) for x,y in re.findall(xy + r' circle \(2.43pt\)',s)]
marked=[(float(x),float(y)) for x,y in re.findall(xy + r' circle \(1.90pt\)',s)]
assert marked==src[21:28] and '(v3) circle (3.15pt)' in s
assert min(dist(z,w) for z in marked for w in src if z!=w)>3.8
print('The seven outlined points form precisely the preimage of vertex 3.')
assert len(src)==70 and len(tgt)==12 and len(poles)==4 and poles==2*tgt[-2:]
phi = (1+sqrt(5))/2
C, S = cos(radians(40)), sin(radians(40))

def stereo(z):
    d = 1+abs(z)**2
    return (2*z.real/d,2*z.imag/d,1-2/d)
def proj(p):
    x,y,z = p
    return (72*x,72*(y*S+z*C))
def depth(p):
    x,y,z = p
    return -y*C+z*S

W = [phi**(-1 if i%2==0 else 1)*exp(1j*pi*i/5) for i in range(10)]
V = [stereo(w) for w in W]+[(0,0,1),(0,0,-1)]
err = [dist(proj(v),pt) for v,pt in zip(V,tgt)]
for i,w in enumerate(W):
    assert abs(w**10+11*w**5-1)<1e-10
    for j in range(7):
        z = w**(1/7)*exp(2j*pi*(j+round((pi*i/5 - phase(w))/(2*pi)))/7)
        assert abs(z**7-w)<1e-12
        err.append(dist(proj(stereo(z)),src[i*7+j]))
assert max(err)<8e-6
spacing=min(dist(x,y) for x,y in combinations(src,2))
assert spacing>3.44
assert min(abs(x) for x,_ in src)>3.22
assert min(dist(p,q) for p in src for q in poles)>6
E={ij for ij in combinations(range(12),2) if abs(dist(V[ij[0]],V[ij[1]])-sqrt(2-2/sqrt(5)))<1e-10}
assert len(E)==30 and set(Counter(i for e in E for i in e).values())=={5}
F={t for t in combinations(range(12),3) if set(combinations(t,2))<=E}
assert len(F)==20
near={e for f in F if sum(depth(V[i]) for i in f)>0 for e in combinations(f,2)}
for style,expected in [('near',near), ('far',E-near)]:
    path=s.split('\\draw['+style+' edge]')[1].split(';')[0]
    pairs = re.findall(r'\(v(\d+)\) -- \(v(\d+)\)',path)
    assert Counter((int(a),int(b)) for a,b in pairs)==Counter(expected)
    print(f'{len(expected)} {style} edges.')
print('Verified all ring coordinates, poles, 10 fibres of size 7 and all 30 edges of the regular icosahedron.')
print(f'Maximum coordinate error {max(err):.6g} pt. Minimum source gap between black dots {spacing-2.44:.3f} pt.')

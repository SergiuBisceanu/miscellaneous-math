"""Two antipodal pairs in Klein coordinates, with their actual conjugates."""
from pathlib import Path
from math import sqrt
phi=(1+sqrt(5))/2
# u=0, -u=infinity. v=1/phi and sigma(v)=-phi are antipodes.
def chord_to_zero(t):
    return 2*abs(t)/sqrt(1+t*t)
a,b=chord_to_zero(1/phi),chord_to_zero(-phi)
assert abs(b/a-phi)<1e-14 and abs(a*a+b*b-4)<1e-14
for t in (1/phi,-phi):
    x=-t*t
    assert abs(x*x+3*x+1)<1e-13
print('Adjacent and opposite-ring chord lengths have ratio phi.')
print('The two negative squared ratios solve X^2 + 3X + 1 = 0.')
side=66
h=round(side*phi/2,5)
lines=[r'\begin{tikzpicture}[x=1pt,y=1pt,line cap=round,font=\small]']
def label(x,y,t):
    lines.append(rf'\node[inner sep=0pt] at ({x},{y}) {{$ {t} $}};')
for x,s in [(-107,0),(107,1)]:
    A,B,C,D=(x-33,h),(x+33,h),(x+33,-h),(x-33,-h)
    lines += [rf'\draw[black!72,line width=.78pt] {A} -- {B} -- {C} -- {D} -- cycle;',
              rf'\draw[black!47,line width=.6pt] {A} -- {C} {B} -- {D};',
              rf'\draw[crimson,line width=1.65pt] {A} -- {D if s else B};']
    for i,pt in enumerate([A,B,C,D]):
        c='crimson' if i in (0,3 if s else 1) else 'black!80'
        lines.append(rf'\fill[{c}] {pt} circle (2.42pt);')
    names=['u','v','-u','-v'] if not s else [r'u^\sigma',r'-v^\sigma',r'-u^\sigma',r'v^\sigma']
    for i,(l,r) in enumerate([A,B,C,D]):
        off=1 if l>x else -1
        label(l+off*(9+3*s+3*(names[i].startswith('-'))),r,names[i])
    label(x,h+11,r'\textcolor{crimson}{1}' if not s else '1')
    label(x-44,0,r'\textcolor{crimson}{\phi}' if s else r'\phi')
    label(x,-h-15,r'-\phi^{-2}' if not s else r'-\phi^2')
lines += [r'\draw[-stealth,black!75,line width=.73pt] (-39,0) -- (39,0);']
label(0,12,r'\sqrt5\mapsto-\sqrt5')
lines.append(r'\end{tikzpicture}%')
Path(__file__).with_name('rectangle.tex').write_text('\n'.join(lines)+'\n')

"""The fixed letters of u(1) on P1(Z/8) times P1(F5)."""
from pathlib import Path
from math import gcd
from itertools import product

def directions(n):
    def rep(a,b):
        if gcd(b,n)==1:
            return a*pow(b,-1,n)%n,1
        return 1,b*pow(a,-1,n)%n
    points=sorted({rep(a,b) for a,b in product(range(n),repeat=2) if gcd(a,b,n)==1},
                  key=lambda p:(p[1]!=1,p if p[1]==1 else p[::-1]))
    action=[points.index(rep(a+b,b)) for a,b in points]
    return points,[i for i,j in enumerate(action) if i==j],action
X,A,cols=directions(8)
Y,B,rows=directions(5)
assert len(X)==12 and A==[8,10] and len(Y)==6 and B==[5]
print("Fixed columns:",[X[i] for i in A])
print("Fixed rows:",[Y[i] for i in B])
print("Fixed letters:",len(A)*len(B),"of",len(X)*len(Y))
# Each polygon represents one orbit of u(1) on the product.
# Compute the orbits directly, then arrange them by the two projections.
def cycles(action):
    unseen=set(range(len(action)))
    while unseen:
        orbit=[]
        i=min(unseen)
        while i in unseen:
            unseen.remove(i)
            orbit.append(i)
            i=action[i]
        assert i==orbit[0]
        yield orbit

all_orbits=list(cycles([a+len(X)*b for b in rows for a in cols]))
assert sorted(map(len,all_orbits))==[1,1,2,5,5,8,10,40]
xx=[0,88,166,238]
yy=[0,-55]
x_orbits=[list(range(8)),[9,11],[8],[10]]
y_orbits=[list(range(5)),[5]]
assert sorted(cycles(cols))==sorted(x_orbits)
assert list(cycles(rows))==y_orbits
lines=[r"\begin{tikzpicture}[x=1pt,y=1pt,font=\small,line cap=round,line join=round]"]
def node(x,y,t,col="black"):
    lines.append(rf"\node[inner sep=0pt,text={col}] at ({x},{y}) {{{t}}};")
def dot(x,y,c,size):
    lines.append(rf"\fill[{c}] ({x},{y}) circle ({size}pt);")
for x,t in zip(xx,[r"$x\in\mathbf Z/8$",r"$y=2,6$","$y=0$","$y=4$"]):
    node(x,42,t)
node(-75,0,r"$r\in\mathbf F_5$")
node(-75,-55,r"$r=\infty$")
for i,columns in enumerate(x_orbits):
    for j,rowset in enumerate(y_orbits):
        letters={a+len(X)*b for a in columns for b in rowset}
        assert any(set(c)==letters for c in all_orbits)
        n=len(letters)
        x,y=xx[i],yy[j]
        if n==1:
            dot(x,y,'crimson',3.3)
        elif n==2:
            lines.append(rf"\draw[diagramink,line width=.7pt] ({x-9},{y})--({x+9},{y});")
            for dx in [-9,9]: dot(x+dx,y,'diagramink',2.2)
        else:
            radius={5:13,8:14,10:18,40:29}[n]
            points=[rf"({90+360*k/n:.3f}:{radius}pt)" for k in range(n)]
            lines.append(rf"\begin{{scope}}[shift={{({x},{y})}}]")
            lines.append(r"\draw[fill=black!4,draw=diagramgray,line width=.6pt] "+"--".join(points)+r"--cycle;")
            for point in points:
                lines.append(rf"\fill[diagramink] {point} circle ({1.46 if n==40 else 2.0}pt);")
            node(0,0,f"${n}$")
            lines.append(r"\end{scope}")
lines.append(r"\end{tikzpicture}%")
Path(__file__).with_name('grid.tex').write_text('\n'.join(lines)+'\n')

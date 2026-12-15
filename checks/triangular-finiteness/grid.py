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
    return points,[i for i,(a,b) in enumerate(points) if rep(a+b,b)==(a,b)]
X,A=directions(8)
Y,B=directions(5)
assert len(X)==12 and A==[8,10] and len(Y)==6 and B==[5]
print("Fixed columns:",[X[i] for i in A])
print("Fixed rows:",[Y[i] for i in B])
print("Fixed letters:",len(A)*len(B),"of",len(X)*len(Y))
lines=[r"\begin{tikzpicture}[x=1pt,y=1pt,font=\small,line cap=round]"]
def node(x,y,t,col="black"):
    lines.append(rf"\node[inner sep=0pt,text={col}] at ({x},{y}) {{{t}}};")
def dot(x,y,c,size):
    lines.append(rf"\fill[{c}] ({x},{y}) circle ({size}pt);")
xx=[18*i+(11 if i>=8 else 0) for i in range(12)]
yy=[-12*i for i in range(6)]
node(63,31,r"$[x:1]$")
node(182,31,r"$[1:y]$")
for l,r in [(0,126),(155,209)]:
    lines.append(rf"\draw[black!47,line width=.5pt] ({l-6},22) -- ({r+6},22);")
for i in A:
    lines.append(rf"\draw[crimson!13,line width=9pt] ({xx[i]},0) -- ({xx[i]},-60);")
for j in B:
    lines.append(rf"\draw[crimson!13,line width=9pt] (0,{yy[j]}) -- (209,{yy[j]});")
for i,(a,b) in enumerate(X):
    node(xx[i],12,f"$ {a if b==1 else b} $",'crimson' if i in A else 'black')
for j,(a,b) in enumerate(Y):
    node(-16,yy[j],f"$ {a} $" if b else r"$\infty$",'crimson' if j in B else 'black')
    for i in range(len(X)):
        hit=i in A and j in B
        dot(xx[i],yy[j],'crimson' if hit else 'black!68',3.3 if hit else 1.52)
lines.append(r"\draw[black!28,line width=.45pt] (237,-62) -- (237,34);")
for y,t in [(20,r"Fixed columns"),(3,r"$y^2=0\bmod 8$"),(-26,"Fixed fraction"),(-46,r"$\displaystyle\frac{2}{12}\cdot\frac{1}{6}=\frac{1}{36}$")]:
    node(300,y,t)
lines.append(r"\end{tikzpicture}%")
Path(__file__).with_name('grid.tex').write_text('\n'.join(lines)+'\n')

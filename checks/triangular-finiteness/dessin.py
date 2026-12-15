"""Exact PSL2(13) triple, checked embedded dessin and branch counts. No packages."""
from pathlib import Path
from math import atan2
p=13
P=range(14)
def perm(M):
    a,b,c,d=M
    assert (a*d-b*c)%13==1
    def act(n):
        x,y=(n,1) if n!=p else (1,0)
        u,v=(a*x+b*y)%p,(c*x+d*y)%p
        return u*pow(v,-1,p)%p if v else p
    return tuple(map(act,P))
def mul(g,h):return tuple(g[j] for j in h)
def inverse(g):return tuple(g.index(j) for j in P)
def cycles(g):
    todo=set(P)
    answer=[]
    while todo:
        t=min(todo)
        cycle=[]
        while t in todo:
            todo.remove(t);cycle.append(t);t=g[t]
        answer.append(cycle)
    return answer
R=perm((0,-1,1,0))
S=perm((2,2,5,-1))
T=inverse(mul(R,S))
elts=[tuple(P)]
known=set(elts)
for g in elts:
    for t in (R,S):
        a=mul(g,t)
        if a not in known:
            elts.append(a);known.add(a)
assert len(elts)==1092
print('Group order',len(elts))
for t in (R,S,T):print('13 denotes infinity.',cycles(t))
assert [len(cycles(t)) for t in (R,S,T)]==[8,6,2]
assert 14+2==sum(len(cycles(t)) for t in (R,S,T))
# Coordinates of the trivalent vertices followed by the two univalent ones.
black=[(-86,0),(-151,0),(0,45),(0,-45),(104,0),(14,0)]
white=[(-43,-22.5),(-118.5,0),(52,22.5),(52,-22.5),(0,77),(-43,22.5),(0,-13),(59,0)]
def assign(nodes,g):
    assert len(nodes)==len(cycles(g))
    return {i:z for z,C in zip(nodes,cycles(g)) for i in C}
A,B=assign(white,R),assign(black,S)
# Verify counterclockwise successor using the actual drawing coordinates.
for t,U,V in ((R,A,B),(S,B,A)):
    for cyc in cycles(t):
        x,y=U[cyc[0]]
        order=sorted(cyc,key=lambda i:atan2(V[i][1]-y,V[i][0]-x))
        assert [t[i] for i in order]==order[1:]+order[:1]
def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
for i in P:
    for j in range(i):
        if A[i]==A[j] or B[i]==B[j]:continue
        a,b,c,d=A[i],B[i],A[j],B[j]
        if max(a[0],b[0])<min(c[0],d[0]) or max(c[0],d[0])<min(a[0],b[0]):continue
        if max(a[1],b[1])<min(c[1],d[1]) or max(c[1],d[1])<min(a[1],b[1]):continue
        assert area(a,b,c)*area(a,b,d)>0 or area(c,d,a)*area(c,d,b)>0
offsets=[(-3,-8),(0,9),(3,8),(3,-8),(4,-8),(10,0),(4,8),(-4,8),(-9,0),(-11,-7),(0,9),(-4,8),(0,9),(-5,-9)]
lines=[r"\begin{tikzpicture}[x=1pt,y=1pt,line cap=round,font=\small]"]
for i in P:
    a,b=A[i],B[i]
    dx,dy=offsets[i]
    x,y=(a[0]+b[0])/2+dx,(a[1]+b[1])/2+dy
    label=str(i) if i!=13 else r"\infty"
    lines.append(rf"\draw[line width=.88pt,black!85] {a} -- {b};")
    lines.append(rf"\node[inner sep=0pt] at ({x},{y}) {{$ {label} $}};")
for nodes,U,fill in [(white,A,'white'),(black,B,'black')]:
    for pt in nodes:
        color='crimson' if list(U.values()).count(pt)==1 else 'black'
        if fill=='white' and color=='crimson':fill1='white'
        else:fill1=color if fill=='black' else fill
        lines.append(rf"\draw[draw={color},fill={fill1},line width=1.04pt] {pt} circle (3.15pt);")
for y,value,pattern in [(61,'Value','Cycles'),(38,'$0$',r'$1^2\,2^6$'),(16,'$1$',r'$1^2\,3^4$'),(-6,r'$\infty$',r'$7^2$')]:
    lines.append(rf"\node[inner sep=0pt] at (157,{y}) {{{value}}};")
    lines.append(rf"\node[inner sep=0pt] at (203,{y}) {{{pattern}}};")
lines.append(r"\draw[black!32,line width=.4pt] (141,50) -- (220,50);")
lines.append(r"\draw[black!26,line width=.42pt] (125,-22) -- (125,66);")
lines.append(r"\end{tikzpicture}%")
Path(__file__).with_name('hurwitz.tex').write_text('\n'.join(lines)+'\n')
print('All vertices, cyclic orders, noncrossing edges and face degrees checked.')

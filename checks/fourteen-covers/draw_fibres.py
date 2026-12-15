"""Rebuild two fibre diagrams and check all local degrees and cycles at seven."""
from pathlib import Path
from collections import Counter
home=Path(__file__).parent
def picture():
    return [r"\begin{tikzpicture}[x=1pt,y=1pt,line cap=round,line join=round,font=\small]"]
def save(name,lines):
    (home/(name+'.tex')).write_text("\n".join(lines+[r"\end{tikzpicture}%"])+"\n")
def node(x,y,t):
    return rf"\node[inner sep=0pt] at ({x},{y}) {{{t}}};"
def dot(x,y,c='black',size='2.1'):
    return rf"\fill[{c}] ({x},{y}) circle ({size}pt);"
def guide(y0,y1):
    return rf"\draw[black!23,line width=.42pt] (0,{y0}) -- (0,{y1});"
lines=picture()+[guide(-11,51)]
for x,s in [(-105,1),(105,-1)]:
    A=set(range(-3,4))
    cycles=sorted({tuple(sorted({a,s*a})) for a in A})
    assert sorted(j for cyc in cycles for j in cyc)==sorted(A)
    lines += [node(x,48,r"$x\longmapsto "+('x' if s==1 else '-x')+r"$")]
    for cyc in cycles:
        if len(cyc)==2:
            a,b=[x+25*k for k in cyc]
            h=10+abs(cyc[0])*11
            lines.append(rf"\draw[line width=.92pt,black!73] ({a},2) .. controls ({a},{h}) and ({b},{h}) .. ({b},2);")
        else:
            t=x+25*cyc[0]
            lines.append(rf"\draw[line width=.84pt,crimson] ({t},2) .. controls ({t-8},16) and ({t+8},16) .. ({t},2);")
        for i in cyc:
            lines.append(dot(x+25*i,1,'crimson' if len(cyc)==1 else 'black!80','2.65'))
            lines.append(node(x+25*i,-10,f'$ {i} $'))
    print('Half-turn sign',s,'cycles in one fixed base fibre',cycles)
    assert 2*sum(len(c)==1 for c in cycles)==(14 if s==1 else 2)
save('sign',lines)

lines=picture()+[guide(-14,50)]
widths=[1,5,5,1]
for x0,s in [(-106,1),(106,5)]:
    lines += [node(x0,48,rf"$|S|={s}$")]
    inertia=[]
    for dx,w in zip([-72,-24,24,72],widths):
        x=x0+dx
        count=1 if w==s else 7
        e=7//count
        assert e*count==7
        inertia+=[w*e]*count
        for k in range(count):
            x1=x+(k-(count-1)//2)*6
            if count==1:
                lines += [rf"\draw[crimson,line width=1.05pt] ({x},0) -- ({x1},29);",dot(x1,29,'crimson','2.85')]
            else:
                lines += [rf"\draw[black!48,line width=.47pt] ({x},0) -- ({x1},29);",dot(x1,29,'black!85','1.65')]
        lines += [dot(x,0,'crimson' if count==1 else 'black!85','2.25'),node(x,-11,f'$ {w} $')]
    assert sum(inertia)==84 and Counter(inertia)==({7:2,5:14} if s==1 else {35:2,1:14})
    print('Support',s,'widths at degree 84',dict(Counter(inertia)))
save('cusps',lines)

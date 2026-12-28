"""Rebuild two fibre diagrams and check all local degrees and cycles at seven."""
from collections import Counter
from pathlib import Path

home = Path(__file__).parent

def picture():
    return [r"\begin{tikzpicture}[x=1pt,y=1pt,line cap=round,line join=round,font=\small]"]

def save(name, lines):
    (home/(name+'.tex')).write_text("\n".join(lines+[r"\end{tikzpicture}%"])+"\n")

def node(x, y, t):
    return rf"\node[inner sep=0pt] at ({x},{y}) {{{t}}};"

def dot(point, color, size):
    return rf"\fill[{color}] {point} circle[radius={size}pt];"

def ring(n, radius):
    return [f"({90-360*i/n:.4f}:{radius}pt)" for i in range(n)]

# The seven points in a fixed fibre form a torsor for F_7. Take the
# unique fixed sheet for the negative sign as the origin of its labelling.
lines = picture()
for x, s in [(-94, 1), (94, -1)]:
    A = set(range(-3,4))
    cycles = sorted({tuple(sorted({a,s*a})) for a in A})
    assert sorted(j for cyc in cycles for j in cyc)==sorted(A)
    lines.append(rf"\begin{{scope}}[shift={{({x},0)}}]")
    vertices = ring(7, 23)
    labels = ring(7, 32)
    lines.append(r"\draw[fill=black!3,draw=diagramguide,line width=.55pt] (0,0) circle[radius=23pt];")
    if s == -1:
        lines.append(r"\draw[diagramgray,densely dashed,line width=.52pt] (0,-25)--(0,23);")
    for cyc in cycles:
        if len(cyc)==2:
            a,b = [vertices[k] for k in cyc]
            lines.append(rf"\draw[diagramink,line width=.83pt] {a}--{b};")
        for i in cyc:
            lines.append(dot(vertices[i],'crimson' if len(cyc)==1 else 'diagramink',2.45))
            anchor = 'east' if i < 0 else ('west' if i > 0 else 'center')
            lines.append(rf"\node[inner sep=0pt,anchor={anchor}] at {labels[i]} {{$ {i} $}};")
    lines.append(r"\end{scope}")
    print('Half-turn sign',s,'cycles in one fixed base fibre',cycles)
    assert 2*sum(len(c)==1 for c in cycles)==(14 if s==1 else 2)
save('sign',lines)

# Plot every sheet. Above a cusp of width w one turn advances the base
# sheet, and on returning it advances the lift precisely at a branch point.
def lift_cycles(width, branched):
    unseen = {(a,b) for a in range(width) for b in range(7)}
    while unseen:
        a,b = start = min(unseen)
        length = 0
        while (a,b) in unseen:
            unseen.remove((a,b))
            length += 1
            a = (a+1) % width
            if a==0 and branched:
                b = (b+1) % 7
        assert (a,b)==start
        yield length

lines = picture()
for x0,s in [(-117,1),(117,5)]:
    lines.append(node(x0,34,rf"$|S|={s}$"))
    inertia = []
    for dx,w in zip([-78,-26,26,78],[1,5,5,1]):
        x = x0+dx
        lengths = list(lift_cycles(w,w==s))
        inertia.extend(lengths)
        assert lengths==([7*w] if w==s else [w]*7)
        lines.append(node(x,-32,f'$ {w} $'))
        lines.append(rf"\begin{{scope}}[shift={{({x},0)}}]")
        centers = ['(0,0)']+ring(6,15)
        for center,n in zip(centers,lengths):
            if n==1:
                lines.append(dot(center,'diagramink',1.8))
                continue
            lines.append(rf"\begin{{scope}}[shift={{{center}}}]")
            vertices = ring(n,{5:5.7,7:15,35:22}[n])
            edge = 'crimson' if w==s else 'diagramgray'
            face = 'crimson!6' if w==s else 'black!3'
            lines.append(rf"\draw[fill={face},draw={edge},line width=.57pt] "+"--".join(vertices)+"--cycle;")
            for point in vertices:
                lines.append(dot(point,'crimson' if w==s else 'diagramink',{5:1.04,7:2.1,35:1.37}[n]))
            lines.append(r"\end{scope}")
        lines.append(r"\end{scope}")
    assert sum(inertia)==84 and Counter(inertia)==({7:2,5:14} if s==1 else {35:2,1:14})
    print('Support',s,'widths at degree 84',dict(Counter(inertia)))
save('cusps',lines)

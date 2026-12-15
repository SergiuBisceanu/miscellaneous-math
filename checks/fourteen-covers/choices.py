"""Generate choices.tex with the Python standard library. Run with python3 choices.py.

The only inexact step is conversion to page coordinates. The icosahedron,
its edges, face visibility and both orbit computations use Z[phi] throughout.
"""
from collections import Counter
from itertools import combinations
from math import sqrt
from pathlib import Path


# A pair (a,b) represents a + b*phi, where phi^2 = 1 + phi.
zero, one, phi = (0, 0), (1, 0), (0, 1)


def negative(x):
    return -x[0], -x[1]


def add(xs):
    a, b = zip(*xs)
    return sum(a), sum(b)


def square(x):
    a, b = x
    return a*a + b*b, 2*a*b + b*b


def sign(x):
    # 2*(a+b*phi) equals (2a+b) + b*sqrt(5).
    a, b = x
    c = 2*a+b
    if b*c < 0:
        t = c if c*c > 5*b*b else b
    else:
        t = c+b
    return (t > 0) - (t < 0)


def cycle(v):
    x, y, z = v
    return z, x, y


def half_turn(v):
    x, y, z = v
    return negative(x), negative(y), z


def antipode(v):
    return tuple(map(negative, v))


# The twelve vertices are the cyclic permutations of (+/-1,+/-phi,0).
V = [(a, b, zero) for a in (negative(one), one) for b in (negative(phi), phi)]
V += [cycle(v) for v in V] + [cycle(cycle(v)) for v in V]
indices = range(12)
opposite = [V.index(antipode(v)) for v in V]


def squared_distance(i, j):
    return add(square(add((x, negative(y)))) for x, y in zip(V[i], V[j]))


short, long, diameter = (4, 0), (4, 4), (8, 4)
assert len(set(V)) == 12 and square(phi) == (1, 1)
assert {add(map(square, v)) for v in V} == {(2, 1)}
pairs = list(combinations(indices, 2))
assert Counter(squared_distance(*e) for e in pairs) == {short:30, long:30, diameter:6}
assert all(squared_distance(i, opposite[i]) == diameter for i in indices)
edges = {e for e in pairs if squared_distance(*e) == short}
faces = [f for f in combinations(indices, 3) if set(combinations(f, 2)) <= edges]
assert len(faces) == 20
assert all(sum(i in e for e in edges) == 5 for i in indices)
assert all(sum(set(e) <= set(f) for f in faces) == 2 for e in edges)


def facing(f):
    # The centroid is on the outward normal. The viewer is along (1,1,1).
    return sign(add(x for i in f for x in V[i]))


assert Counter(map(facing, faces)) == {-1:10, 1:10}
visible = {e for f in faces if facing(f) > 0 for e in combinations(f, 2)}
assert len(visible) == 18


def allowed_pairs(rotation, order):
    """The orbits disjoint from their antipodes, paired under negation."""
    move = [V.index(rotation(v)) for v in V]
    assert sorted(move) == list(indices)
    assert all(squared_distance(i, j) == squared_distance(move[i], move[j]) for i,j in pairs)
    seen, answer = set(), set()
    for i in indices:
        if i in seen:
            continue
        orb = {i}
        j = move[i]
        while j != i:
            orb.add(j)
            j = move[j]
        assert len(orb) == order
        seen.update(orb)
        neg = frozenset(opposite[k] for k in orb)
        if orb.isdisjoint(neg):
            answer.add(frozenset((frozenset(orb), neg)))
    assert len(answer) == 2
    return answer


def check_choices(rotation, order, choices):
    allowed = allowed_pairs(rotation, order)
    for selected, length in zip(choices, (short, long)):
        assert len(selected) == order
        assert {squared_distance(i,j) for i,j in combinations(selected, 2)} == {length}
        pair, = (p for p in allowed if frozenset(selected) in p)
        allowed.remove(pair)
    assert not allowed


# In each pair both marked sets are orbits of one fixed rotation.
sets = [(5,7), (10,11), (3,7,11), (2,6,10)]
check_choices(half_turn, 2, sets[:2])
check_choices(cycle, 3, sets[2:])


def depth(i):
    return add(V[i])


def depth_difference_squared(i, j):
    return square(add((depth(i), negative(depth(j)))))


# Orthogonal projection drops (depth difference)^2/3 from squared distances.
# For k=2 the two losses are exactly one third. For k=3 both vanish.
for selected, length in zip(sets, (short, long, short, long)):
    for i,j in combinations(selected, 2):
        assert depth_difference_squared(i,j) == (length if len(selected)==2 else zero)


def project(v):
    # Screen basis (1,-1,0)/sqrt(2), (1,1,-2)/sqrt(6).
    x,y,z = [a + b*(1+sqrt(5))/2 for a,b in v]
    return complex((x-y)/sqrt(2), (x+y-2*z)/sqrt(6))


# One rotation in the image plane puts vertex 3 at the top of the small triangle.
unit = 19
turn = 1j * abs(project(V[3])) / project(V[3])
P = [unit * turn * project(v) for v in V]
assert min(abs(P[i]-P[j]) for i,j in pairs) > 13
assert max(abs(c.imag) for c in P) < 35.51


def clearance(i, j, k):
    chord = P[j]-P[i]
    offset = P[k]-P[i]
    foot = min(1, max(0, (offset/chord).real))
    return abs(offset - foot*chord)


for selected in sets:
    for i,j in combinations(selected, 2):
        assert min(clearance(i,j,k) for k in indices if k not in (i,j)) > 4.18


def point(c):
    def number(x):
        return '0' if abs(x) < 1e-8 else f'{x:.5f}'
    return f'({number(c.real)},{number(c.imag)})'


def path(e):
    return ' -- '.join('(q%d)' % i for i in e)


def diagram():
    offsets = (-166, -69, 69, 166)
    rows = []
    for dx, selected in zip(offsets, sets):
        triple = selected if len(selected) == 3 else selected + (-1,)
        rows.append('/'.join(map(str, (dx,) + triple)))
    yield r"""\begin{tikzpicture}[x=1pt,y=1pt,scale=1.072,line cap=round,line join=round,
  hidden wire/.style={draw=black!31,line width=.39pt,dash pattern=on 1.65pt off 1.45pt},
  front wire/.style={draw=black!47,line width=.49pt},
  chosen chord/.style={draw=choicecrimson,line width=1.26pt,
    preaction={draw=white,line width=2.15pt}}]
  \definecolor{choicecrimson}{HTML}{991F37}
  \path[use as bounding box] (-200,-58) rectangle (200,38);
  % Orthographic projection along (1,1,1) of cyclic permutations of (+/-1,+/-phi,0).
  % The common roll puts the two triangles upright. In both pairs the length ratio is phi.
  % The two sets on the left are orbits under (x,y,z) -> (-x,-y,z).
  % The two on the right are orbits under (x,y,z) -> (z,x,y).
  \foreach \shiftx/\firstv/\secondv/\thirdv in"""
    yield '    {' + ','.join(rows) + '}{'
    yield r'    \begin{scope}[xshift=\shiftx pt]'
    for i, c in enumerate(P):
        yield '      \\coordinate (q%d) at %s;' % (i, point(c))
    for label, group in [('hidden wire', edges-visible), ('front wire', visible)]:
        yield '      \\draw[%s]' % label
        sections = [path(e) for e in sorted(group)]
        for i in range(0,len(sections),3):
            yield '        ' + '   '.join(sections[i:i+3]) + (';' if i+3==len(sections) else '')
    yield r"""      \foreach \iv in {0,...,11} \fill[black!53] (q\iv) circle (.81pt);
      \ifnum\thirdv<0
        \draw[chosen chord] (q\firstv) -- (q\secondv);
      \else
        \draw[chosen chord] (q\firstv) -- (q\secondv) -- (q\thirdv) -- cycle;
        \fill[choicecrimson] (q\thirdv) circle (2.12pt);
      \fi
      \fill[choicecrimson] (q\firstv) circle (2.12pt) (q\secondv) circle (2.12pt);
    \end{scope}
  }
  \node[font=\small] at (-166,-49) {Edge};
  \node[font=\small] at (-69,-49) {Long chord};
  \node[font=\small] at (69,-49) {Face};
  \node[font=\small] at (166,-49) {Long triangle};
\end{tikzpicture}%"""


if __name__ == '__main__':
    Path(__file__).with_name('choices.tex').write_text('\n'.join(diagram())+'\n')
    print('Verified 12 vertices, 30 edges and 20 faces.')
    print('For each fixed C2 and C3, exactly two pairs of antipodal orbits qualify.')
    print('Both projected ratios equal phi. All marks clear unrelated vertices.')

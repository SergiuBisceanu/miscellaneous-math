"""Independent appendix audit with the Python standard library.

The exact calculations concern the decimal CSV entries. They do not bound
the error of the forward solver. Use --write to regenerate the two compact
tables after a new forward solve. With no arguments this script only reads.
"""
import argparse
import csv
import io
import math
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path

getcontext().prec = 60

HERE = Path(__file__).resolve().parent
OUT = HERE / "results"
SHAPES = (2, 7, 24)
N = 42

def read(path):
    with path.open(newline="") as src:
        return list(csv.DictReader(src))

def table(name, fields, rows, write):
    stream = io.StringIO()
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(fields.split())
    w.writerows(rows)
    text = stream.getvalue()
    if write:
        (OUT / name).write_text(text)
    assert (OUT / name).read_text() == text, name

def compare(x, a, b):
    # Positive gap means the correct nominal template a is closer than b.
    z = [p-q for p,q in zip(a,b)]
    gap = sum((s-q)**2 - (s-p)**2 for s,p,q in zip(x,a,b))
    margin = gap / (2 * sum(map(abs,z)))
    # The noise in a half-difference has variance 1/2 for sigma = 1 uT.
    # The tail is the probability of crossing this one decision plane.
    tail = math.erfc(float(gap)/(2*math.sqrt(float(sum(t*t for t in z))))) / 2
    return margin, tail

def fixed_pair_errors(signals, templates, offset, repeats):
    # The ideal first readings decrease as m increases. Integrate both
    # Gaussian tails outside the correct interval. For the two end classes
    # one endpoint is infinite. All units here are microtesla.
    means = [float(templates[m][0]) for m in SHAPES]
    assert means[0] > means[1] > means[2]
    edges = [math.inf, (means[0]+means[1])/2, (means[1]+means[2])/2, -math.inf]
    scale = math.sqrt(repeats)
    tails = []
    for (m,k),v in signals.items():
        if abs(k) <= offset:
            j = SHAPES.index(m)
            z = float(v[0])
            tails.append((math.erfc((edges[j]-z)*scale)+math.erfc((z-edges[j+1])*scale))/2)
    return 36000 * math.fsum(tails) / len(tails)

def audit(write=False):
    nominal = read(OUT / "latitude.csv")
    assert len(nominal) == 336
    templates = {}
    for m in SHAPES:
        templates[m] = [1000*Q(row[f"Bz_over_b_{m}"]) for row in nominal[::8]]
    for j,row in enumerate(nominal[::8]):
        angle = math.tau*j/N
        assert int(row["site_id"]) == 8*j
        for key,expect in zip("xyz", (math.sqrt(2)*math.cos(angle),math.sqrt(2)*math.sin(angle),0.5)):
            assert abs(float(row[key])-expect) < 1e-12
    table("templates.csv","m j nominal_D_uT",
          ([m,j,str(Decimal(v.numerator)/Decimal(v.denominator))] for m in SHAPES for j,v in enumerate(templates[m])), write)
    signals = {}
    for row in read(OUT / "offset_maps.csv"):
        m,dx,j = int(row["m"]),Q(row["common_dx"]),int(row["j"])
        k = round(1000*dx)
        assert abs(1000*dx-k) < Q(1,10**11)
        u = signals.setdefault((m,k),[])
        assert j == len(u)
        u.append(Q(row["D_uT"]))
    assert set(signals) == {(m,k) for m in SHAPES for k in range(-20,21)}
    assert all(len(u)==N for u in signals.values())
    # Check every unshifted signal against the independently exported scan.
    probes = read(OUT / "both_drives.csv")
    assert len(probes)==126
    assert {(int(r["m"]),int(r["j"])) for r in probes} == {(m,j) for m in SHAPES for j in range(N)}
    for row in probes:
        m,j = int(row["m"]),int(row["j"])
        assert abs(float(row["axial_upper_uT"])+1040.24419) < 1e-5
        assert abs(float(row["axial_lower_uT"])+1040.24419) < 1e-5
        assert Q(row["horizontal_upper_uT"]) == signals[m,0][j]
        assert Q(row["horizontal_lower_uT"]) == -signals[m,0][j]
    # Check the convergence numbers in A.3 from the same tables as the PDF.
    axial = read(HERE / "axial" / "axial_refinement.csv")
    for n, value in [(32,1.06e-6),(64,2.93e-12)]:
        level = [r for r in axial if int(r["n_theta"])==int(r["n_phi_per_fold"])==n]
        assert sorted(int(r["m"]) for r in level)==list(SHAPES)
        assert math.isclose(max(float(r["max_abs_Bz_error"]) for r in level), value, rel_tol=.004)
    fine = [r for r in read(OUT / "refinement.csv") if r["grid"]=="fine"]
    assert sorted(int(r["m"]) for r in fine)==list(SHAPES)
    assert max(float(r["max_map_change_vs_previous"]) for r in fine) < 5e-7
    # The two displayed harmonics use only the 42 nominal sites.
    for m,expected in zip(SHAPES,((4.0002,0),(0,.80682),(0,0))):
        for k,target in zip((3,8),expected):
            z = sum(float(x)*complex(math.cos(math.tau*k*j/N),-math.sin(math.tau*k*j/N))
                    for j,x in enumerate(templates[m]))
            assert abs(2*abs(z)/N-target) < (1e-4 if target else 1e-9)
    rows, margins, missed = [], [], []
    expected = {0:[],20:[]}
    for (m,k),u in sorted(signals.items()):
        a=templates[m]
        alts=[b for b in SHAPES if b!=m]
        one = min(SHAPES,key=lambda b: abs(templates[b][0]-u[0]))
        if one!=m:
            missed.append((m,k))
        assert len({abs(templates[b][0]-u[0]) for b in SHAPES})==3
        tests=[compare(u,a,templates[b]) for b in alts]
        d,rival=min((q,b) for (q,_),b in zip(tests,alts))
        assert d > Q(42,100)
        margins.append((d,m,k,rival))
        rows.append((m,k,f"{float(u[0]):.8f}",one,rival,f"{float(d):.9f}"))
        tails=[p for _,p in tests]
        for offset in expected:
            if abs(k)<=offset:
                expected[offset].append((max(tails),sum(tails)))
    table("margins.csv","m dx_thousandths D0_uT one_pair_choice limiting_rival margin_uT",rows,write)
    assert missed==[(7,k) for k in range(-20,-12)]+[(24,k) for k in range(12,21)]
    worst,m,k,b=min(margins)
    assert (m,k,b)==(24,-20,7)
    assert Q(4236488,10**7) < worst < Q(4236489,10**7)
    mid=(templates[7][0]+templates[24][0])/2
    assert round(float(mid),2)==-29.96 and round(float(signals[24,12][0]),2)==-29.92
    print(f"123 noiseless cases. Pair misses {len(missed)}, scan misses 0.")
    print(f"Minimum tolerance {float(worst):.10f} uT at m={m}, dx={k}/1000 against m={b}.")
    for offset,bounds in expected.items():
        low,high=[36000*math.fsum(xs)/len(bounds) for xs in zip(*bounds)]
        assert 16.69 < low <= high < 16.74 and high-low<1e-10
        one, rep = [fixed_pair_errors(signals,templates,offset,n) for n in (1,42)]
        print(f"Expected errors per 36000, max shift {offset}/1000: "
              f"pair {one:.4f}, repeats {rep:.6g}, scan {low:.8f} to {high:.8f}")
    # Recount the two methods common to the original and matched trials.
    counts=read(OUT / "offset_trials.csv")
    for dx,want in [(0,[3184,0,12]),(.02,[5715,4933,18])]:
        match=[r for r in read(OUT/"equal_budget.csv") if float(r["sigma_uT"])==1
               and float(r["max_common_dx"])==dx]
        assert len(match)==1 and int(match[0]["trials"])==36000
        assert [int(match[0][i]) for i in ("one_pair_errors","repeat42_errors","scan42_errors")]==want
        for method,target in zip(("pair","all"),(want[0],want[2])):
            subset=[r for r in counts if float(r["sigma_uT"])==1
                    and float(r["max_common_dx"])==dx and r["method"]==method]
            assert sorted(int(r["true_m"]) for r in subset)==list(SHAPES)
            assert all(sum(int(r[f"assigned_{j}"]) for j in SHAPES)==12000 for r in subset)
            assert sum(12000-int(r["assigned_"+r["true_m"]]) for r in subset)==target
    film=read(HERE/"measurements"/"olsen-fig1.csv")
    assert [float(row["r_mm"]) for row in film]==[i/4 for i in range(13)]
    assert [float(row["Bz_mT"]) for row in film]==[1.9,1.9,2,2,2,1.9,1.7,1.5,1.1,.6,-.6,-5.7,-9.5]
    print("Probe coordinates, two drives, harmonics, counts and rounded film values checked.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without optimisation to enable all assertions")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    audit(parser.parse_args().write)

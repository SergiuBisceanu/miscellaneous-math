"""Encode the signed decimal inputs as exact translated naturals for Lean.

Only the data and the stated predictions are generated. The comparison
algorithm is in Grid.lean. Run this from the repository root with lake env.
"""
import csv
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MS = (2,7,24)
SCALE = 10**40

def rows(name):
    with (ROOT / "results" / name).open(newline="") as src:
        return list(csv.DictReader(src))

def vector(values):
    result=[]
    assert len(values)==42
    for v in values:
        n=(v+64)*SCALE
        assert n.denominator==1 and n>=0
        result.append(str(n.numerator))
    return "[\n  "+",\n  ".join(", ".join(result[j:j+3]) for j in range(0,42,3))+"]"

def lean_text():
    source=(ROOT / "Grid.lean").read_text()
    yield source
    yield f"\ndef unitScale : Nat := {SCALE}"
    yield "example : unitScale = 10^40 := by decide +kernel"
    templates=rows("latitude.csv")
    assert len(templates)==336
    for m in MS:
        values=[1000*Fraction(r[f"Bz_over_b_{m}"]) for r in templates[::8]]
        yield f"def t{m} : List Nat := {vector(values)}"
    signals={}
    for row in rows("offset_maps.csv"):
        key=Fraction(row["common_dx"])*1000
        assert abs(key-round(key)) < Fraction(1,10**11)
        u=signals.setdefault((int(row["m"]),round(key)),[])
        assert len(u)==int(row["j"])
        u.append(Fraction(row["D_uT"]))
    assert len(signals)==123
    for m in MS:
        for index,k in enumerate(range(-20,21)):
            label=f"scan{m}_{index}"
            yield f"\ndef {label} : List Nat := {vector(signals[m,k])}"
            # Predicted single-pair winners. The exact transition indices
            # are part of the checked statement, never read from the solver.
            winner=24 if m==7 and k<=-13 else 7 if m==24 and k>=12 else m
            for b in MS:
                if b!=m:
                    yield (f"example : safe unitScale 4236488 {label} t{m} t{b} = true "
                           ":= by decide +kernel")
                if b!=winner:
                    yield (f"example : nearer {label} t{winner} t{b} = true "
                           ":= by decide +kernel")
    yield "example : safe unitScale 4236489 scan24_0 t24 t7 = false := by decide +kernel"

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/"ScanGrid.lean"
        path.write_text("\n".join(lean_text())+"\n")
        subprocess.run(["lean","-DwarningAsError=true",str(path)],check=True)
    print("Lean checked 246 scan comparisons, a limiting witness and 123 single-pair winners.")

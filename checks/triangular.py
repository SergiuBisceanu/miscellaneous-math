"""Run with Python 3.10+ and the standard library from any directory."""
from pathlib import Path
import tempfile
import difflib
import subprocess
import shutil
import sys

def compare(a,b,name):
    if a!=b:
        print("".join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),
                              fromfile="included", tofile="recomputed")))
        raise SystemExit("Mismatch in "+name)

if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")

root=Path(__file__).resolve().parent
folders=['fourteen-covers','triangular-finiteness']
regenerate={'choices':['choices.tex'],'draw_fibres':['sign.tex','cusps.tex'],
            'dessin':['hurwitz.tex'],'rectangle':['rectangle.tex'],'grid':['grid.tex']}
with tempfile.TemporaryDirectory() as temp:
    for folder in folders:
        print(folder,flush=True)
        original=root/folder
        trial=Path(temp)/folder
        shutil.copytree(original,trial)
        paper=root.parent/"papers"/folder
        for fig in paper.glob("*.tex"):
            shutil.copyfile(fig,trial/fig.name)
        for script in sorted(trial.glob("*.py")):
            names=regenerate.get(script.stem,[])
            for name in names:
                (trial/name).unlink()
            result=subprocess.check_output([sys.executable,'-B',script.name],
                                           cwd=trial,text=True)
            out=script.with_suffix('.txt')
            compare((original/out.name).read_text(),result,out.name)
            for name in names:
                compare((paper/name).read_text(),(trial/name).read_text(),name)
            print("  OK",script.name,*names,flush=True)
print("All finite checks and generated figures agree.")

"""Compile the transitive HoTT imports using Lean's own dependency resolver."""
from pathlib import Path
import subprocess

lean = Path("../bin/lean").resolve()
seen = set()


def build(obj):
    if obj in seen:
        return
    seen.add(obj)
    src = obj.with_suffix(".hlean")
    deps = subprocess.check_output([lean, "--deps", src], text=True)
    for dep in deps.splitlines():
        if dep.endswith(".olean"):
            build(Path(dep).resolve())
    print(src.relative_to(Path.cwd()), flush=True)
    subprocess.run([lean, "-j2", "-o", obj, src], check=True)


for target in ["types/fin", "types/equiv", "types/fiber", "types/sum", "prop_trunc",
               "function", "types/trunc", "homotopy/sphere2", "homotopy/EM"]:
    build(Path(target).with_suffix(".olean").resolve())

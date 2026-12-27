#!/bin/sh
# Set LEAN to the path of a Lean 2 executable with its HoTT library built.
set -eu
LEAN=${LEAN:-lean}
case "$LEAN" in
  /*) ;;
  */*) LEAN="$(pwd)/$LEAN" ;;
  *) LEAN=$(command -v "$LEAN") ;;
esac
cd "$(dirname "$0")"
unset HLEAN_PATH
"$LEAN" --version
work=$(mktemp -d "${TMPDIR:-/tmp}/fibres.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp ./*.hlean "$work/"
cd "$work"
for name in Constant Limit Local Pre Diagonal Quasi Fibres Split Maps Sharp Resplit Relative Truncation Answers; do
  echo "Checking $name"
  "$LEAN" -j2 -t0 -o "$name.olean" "$name.hlean"
done
"$LEAN" -j2 -t0 Audit.hlean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
lines=Path('audit.log').read_text().splitlines()
small={'function_extensionality','univalence'}
large=small|{'trunc.is_trunc_trunc','quotient.eq_of_rel','quotient.rec_eq_of_rel'}
none={'no axioms'}
ext={'function_extensionality'}
expected={
    'pre_preserved': ext,
    'resplit': small,
    'split_equiv': small,
    'relative.truncation': none,
    'pre_at_constant': small,
    'quasi_at_family': small,
    'quasi_at_constant': small,
    'forget_all': small,
    'pre_classification': small,
    'quasi_upper': small,
    'separated.classification': small,
    'quasi_classification': small,
    'pre_equiv_iff': small,
    'i_extra_equiv_iff': small,
    'pre_embedding_iff': small,
    'quasi_embedding_iff': small,
    'problem10_2': large,
    'problem10_3': large,
}
keys=list(expected)
starts=[next(i for i,s in enumerate(lines) if s.startswith(k+' :') or s.startswith(k+'.{')) for k in keys]+[len(lines)]
for i,k in enumerate(keys):
    block=lines[starts[i]+1:starts[i+1]]
    axioms={s.strip() for s in block if s.strip() and not s.startswith(' ')}
    if axioms != expected[k]:
        raise SystemExit('Unexpected axiom report for '+k+' '+str(axioms))
print('All',len(keys),'dependency reports match the declared foundations.')
PY

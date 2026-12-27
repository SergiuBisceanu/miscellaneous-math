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
for name in Constant Limit Local Pre Diagonal Quasi Fibres Split Maps Sharp Resplit Relative Truncation Answers \
  Vertical Reflection SecondVertical LiftWitness LocalSystem Monodromy CircleComponent ThreeComponent Connected \
  Top AtWitness Detection Variation Components AllDegrees \
  IdentityTest Odd Line Average Descent PairCover Cover Thirds Degrees RankOne \
  Examples Adjoints Comparison Evaluation; do
  echo "Checking $name"
  "$LEAN" -j2 -t0 -o "$name.olean" "$name.hlean"
done
"$LEAN" -j2 -t0 Audit.hlean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
lines=Path('audit.log').read_text().splitlines()
small={'function_extensionality','univalence'}
trExt={'function_extensionality','trunc.is_trunc_trunc'}
localSystem=small|{'trunc.is_trunc_trunc'}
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
    'vertical_quasi': ext,
    'vertical_quasi_second': ext,
    'vertical_embedding': small,
    'lift_over': localSystem,
    'monodromy.kill': localSystem,
    'equivalent_connected': localSystem,
    'embedding_connected': localSystem,
    'circle_component.connected': localSystem,
    'three_component.connected': localSystem,
    'circle_component.double_loops': large,
    'circle_component.reflection': large,
    'circle_component.equivalence': large,
    'circle_component.not_one_type': large,
    'circle_component.extra_not_equiv': large,
    'three_component.triple_loops': large,
    'three_component.reflection': localSystem|{'quotient.eq_of_rel'},
    'three_component.embedding': large,
    'three_component.not_two_type': large,
    'three_component.extra_not_embedding': large,
    'point_needed': large,
    'constant_connected': localSystem,
    'circle_component.two_type': large,
    'circle_component.double_mul': large,
    'three_component.three_type': localSystem,
    'three_component.triple_mul': large,
    'vertical_quasi_all': ext,
    'vertical_detection': small,
    'degree.lift': localSystem,
    'degree.kill': localSystem,
    'theorem_B': localSystem,
    'components.connectivity_Y': localSystem|{'quotient.eq_of_rel'},
    'components.truncation_Y': {'trunc.is_trunc_trunc'},
    'components.degree': large,
    'components.degree_add': large,
    'components.connected': localSystem,
    'components.truncated': localSystem,
    'components.top_loops': large,
    'components.top_mul': large,
    'components.reflection': localSystem|{'quotient.eq_of_rel'},
    'components.lower_bound': large,
    'components.before': large,
    'components.after': large,
    'components.after_upper': localSystem,
    'all_degrees': large,
    'identity.pre_i_fibre': small,
    'identity.quasi_fibre': small,
    'identity_test': small,
    'odd.unique': ext,
    'odd.another_section': localSystem,
    'odd.odd_section': localSystem,
    'line.dichotomy': none,
    'line.reversal': localSystem,
    'rank_one.classification': localSystem,
    'rank_one.lower': localSystem,
    'rank_one.higher': small,
    'rank_one.reversing': localSystem,
    'rank_one.after': small,
    'components.sharp': large,
    'components.integral': large,
    'average': localSystem,
    'jump.equivalence': localSystem,
    'jump.cover_equivalence': localSystem,
    'pairs.marked': localSystem,
    'pairs.cover': localSystem,
    'pairs.swap': localSystem,
    'jump.reflection': trExt,
    'jump.maximal': localSystem,
    'thirds.double': ext,
    'thirds.power': large,
    'jump.divisible': large,
    'jump.arbitrary_jumps': large,
    'examples.sphere_two': large,
    'examples.em_fibre': large,
    'examples.em_three': large,
    'examples.sawin': large,
    'adjoints.identity_equiv': ext,
    'adjoints.sections': small,
    'identity.invertible_fibre': small,
    'identity.comparison': small,
    'three_component.pi_three': large,
    'three_component.adjoint_contraction': large,
    'three_component.counterexample': large,
    'gottlieb.coords': ext,
    'gottlieb.at_base': localSystem,
    'gottlieb.fixed_iff': localSystem,
    'gottlieb.trivial_iff': localSystem,
    'gottlieb.criterion': localSystem,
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

import Answers
open splitid splitid.answers
set_option pp.width 100
set_option pp.implicit true
check @pre_preserved
print axioms pre_preserved
check @resplit
print axioms resplit
check @split_equiv
print axioms split_equiv
check @relative.truncation
print axioms relative.truncation
check @pre_at_constant
print axioms pre_at_constant
check @quasi_at_family
print axioms quasi_at_family
check @quasi_at_constant
print axioms quasi_at_constant
check @forget_all
print axioms forget_all
check @pre_classification
print axioms pre_classification
check @quasi_upper
print axioms quasi_upper
check @separated.classification
print axioms separated.classification
check @quasi_classification
print axioms quasi_classification
check @pre_equiv_iff
print axioms pre_equiv_iff
check @i_extra_equiv_iff
print axioms i_extra_equiv_iff
check @pre_embedding_iff
print axioms pre_embedding_iff
check @quasi_embedding_iff
print axioms quasi_embedding_iff
check @problem10_2
print axioms problem10_2
check @problem10_3
print axioms problem10_3

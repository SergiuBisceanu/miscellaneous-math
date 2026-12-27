/- In degrees -2 and -1 the two summands cannot in general be replaced by X. -/
import Monodromy CircleComponent ThreeComponent
open eq equiv sigma sigma.ops pi function is_trunc is_conn trunc int algebra
namespace splitid

namespace circle_component

theorem equivalence : is_equiv (@i X) :=
  equivalent_connected b connected two_type reflection torsion_free

theorem not_one_type : ¬is_trunc 1 X :=
begin
  intro t, apply int.zero_ne_one,
  have ctr : is_contr ℤ, from is_trunc_equiv_closed -2 double_loops
    (iff.mp (is_trunc_iff_is_contr_loop_succ 1 X) t b),
  exact @eq_of_is_contr ℤ ctr 0 1
end

theorem extra_not_equiv : ¬is_equiv (@i (extra X)) :=
  λ h, not_one_type (iff.mp (i_extra_equiv_iff X) h)

end circle_component

namespace three_component

definition triple_zero : triple_loops idp = 0 :=
  @add_right_cancel ℤ _ _ (triple_loops idp) _
    ((triple_mul idp idp)⁻¹ ⬝ (zero_add _)⁻¹)

definition torsion_free (l : three b) (h : l = l⁻¹) : l = idp :=
begin
  apply inj triple_loops,
  have k : triple_loops l + triple_loops l⁻¹ = 0,
    from (triple_mul l l⁻¹)⁻¹ ⬝ ap triple_loops (con.right_inv l) ⬝ triple_zero,
  exact circle_component.no_neg (neg_eq_of_add_eq_zero k ⬝ ap triple_loops h⁻¹)
    ⬝ triple_zero⁻¹
end

theorem embedding : is_embedding (@i X) :=
  embedding_connected b connected three_type reflection torsion_free

theorem not_two_type : ¬is_trunc 2 X :=
begin
  intro t, apply int.zero_ne_one,
  have ctr : is_contr ℤ, from is_trunc_equiv_closed -2 triple_loops
    (iff.mp (is_trunc_iff_is_contr_loop_succ 2 X) t b),
  exact @eq_of_is_contr ℤ ctr 0 1
end

theorem extra_not_embedding : ¬is_embedding (@i (extra X)) :=
  λ h, not_two_type (iff.mp (quasi_embedding_iff X) h)

end three_component

/- The unrestricted version of quasi_classification is false. -/
theorem point_needed :
    ¬(Π (n : ℕ₋₂) (X : Type₁), is_trunc_fun n (@i X) ↔ is_trunc (n.+2.+1) X) :=
  λ h, three_component.not_two_type
    (iff.mp (h -1 three_component.X)
      (@is_prop_fiber_of_is_embedding _ _ i three_component.embedding))

end splitid

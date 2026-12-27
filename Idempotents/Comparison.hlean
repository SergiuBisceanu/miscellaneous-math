/- The identity fibre and 2-adjoint structures. -/
import Adjoints IdentityTest Connected
open eq equiv is_equiv function pointed is_conn is_trunc fiber sigma sigma.ops trunc int
namespace splitid

namespace identity
universe variable u

/- Invertibility forces the pre-idempotent fibre to be contractible
   for every choice of the witness, including noncanonical ones. -/
definition invertible_fibre {X : Type.{u}} (p : Pre X) (h : is_equiv p.1) :
    is_contr (fiber (piQ ∘ (@i X)) p) :=
  let v := @eq_of_is_contr _ (invertible_pre X) ⟨pre X, is_equiv_id X⟩ ⟨p,h⟩ in
  transport (λ t : Pre X, is_contr (fiber (piQ ∘ (@i X)) t))
    (ap sigma.pr1 v) (pre_i_fibre X)

definition comparison (X : Type.{u}) :
    fiber i (⟨pre X, origin X⟩ : Quasi X) ≃ adjoints.two_adj (@id X) :=
  quasi_fibre (origin X) ⬝e pi.eq_equiv_homotopy (origin X) (origin X) ⬝e
    (adjoints.identity_equiv X)⁻¹ᵉ
end identity

namespace three_component

/- Here b is the base point of BAut(K(ℤ,2)). -/
definition pi_three : π[3] (pointed.Mk b) ≃ ℤ :=
  @trunc_equiv 0 (three b) (@is_set_loopn 3 (pointed.Mk b) three_type) ⬝e triple_loops

theorem adjoint_contraction : is_contr (adjoints.two_adj (@id X)) :=
  is_trunc_equiv_closed_rev -2 (adjoints.identity_equiv X)
    (identity_test 1 (@is_prop_fiber_of_is_embedding _ _ i embedding))

/- The general inference preceding Corollary 3.14 of Carranza et al.
   fails even for a connected 3-type. -/
theorem counterexample :
    (¬is_contr (π[3] (pointed.Mk b))) × is_contr (adjoints.two_adj (@id X)) :=
  prod.mk (λ h, int.zero_ne_one (@eq_of_is_contr ℤ
            (is_trunc_equiv_closed -2 pi_three h) 0 1)) adjoint_contraction

end three_component
end splitid

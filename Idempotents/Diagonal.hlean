/- The homotopy fibre of the constant-family map. -/
import types.fiber types.sum
open eq equiv fiber sigma sigma.ops sum is_trunc function

namespace splitid
universe variable u
variables {A B T : Type.{u}}

definition diag (z : B) : A → B := λ x, z

/- Keep the value at a as a separate path p.  The pair (z,p) contracts. -/
definition diagonal_fiber (a : A) (b : B) :
  fiber (diag : B → A → B) (diag b) ≃ (Σ h : A → (b = b), h a = idp) :=
begin
  refine fiber.sigma_char _ _ ⬝e _,
  transitivity Σ z : B, A → z = b,
  { apply sigma_equiv_sigma_right, intro z,
    exact eq_equiv_homotopy (diag z : A → B) (diag b) },
  transitivity Σ (z : B) (h : A → z = b) (p : z = b), h a = p,
  { symmetry, apply sigma_equiv_sigma_right, intro z,
    apply sigma_equiv_of_is_contr_right, intro h, apply is_contr_sigma_eq },
  { refine sigma_equiv_sigma_right (λ z, !sigma_comm_equiv) ⬝e _,
    exact sigma_sigma_eq_left b (λ z p, Σ h : A → z = b, h a = p) }
end

definition by_cases_extra (T B : Type.{u}) :
  (Σ z : B, T → B) ≃ (poly_unit.{u} ⊎ T → B) :=
begin
  fapply equiv.MK,
  { intro s, exact sum.rec (λ a, s.1) s.2 },
  { intro h, exact ⟨h (inl poly_unit.star), λ t, h (inr t)⟩ },
  { intro h, apply eq_of_homotopy, intro x, induction x with a t,
    { induction a, reflexivity }, { reflexivity } },
  { intro s, induction s, reflexivity }
end

definition based_extra (T : Type.{u}) (b : B) :
  (Σ h : poly_unit.{u} ⊎ T → B, h (inl poly_unit.star) = b) ≃ (T → B) :=
  (sigma_equiv_sigma_left' (by_cases_extra T B))⁻¹ᵉ ⬝e
  (fiber.sigma_char (@pr1 B (λ z, T → B)) b)⁻¹ᵉ ⬝e
  fiber_pr1 (λ z, T → B) b

definition diag_extra (T : Type.{u}) (b : B) :
  fiber (diag : B → (poly_unit.{u} ⊎ T) → B) (diag b) ≃ (T → b = b) :=
  diagonal_fiber (inl poly_unit.star) b ⬝e based_extra T (idpath b)

/- The right coproduct injection induces equivalences on loop spaces. -/
definition one_inr (b : T) :
  ((inr b : poly_unit.{u} ⊎ T) = inr b) ≃ (b = b) :=
  sum_eq_equiv (inr b : poly_unit.{u} ⊎ T) (inr b) ⬝e (equiv_lift (b = b))⁻¹ᵉ

definition two_inr (b : T) :
  (idpath (inr b : poly_unit.{u} ⊎ T) = idpath (inr b)) ≃ (idpath b = idpath b) :=
  eq_equiv_fn_eq (one_inr b) idp idp

definition three_inr (b : T) :
  (idpath (idpath (inr b : poly_unit.{u} ⊎ T)) = idpath (idpath (inr b))) ≃
  (idpath (idpath b) = idpath (idpath b)) :=
  eq_equiv_fn_eq (two_inr b) idp idp

end splitid

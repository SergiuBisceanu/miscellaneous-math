/- D. Carranza, J. Chang, K. Kapulkin and R. Sandford,
   2-adjoint equivalences in homotopy type theory, Def. 3.12 and Thm. 3.13.
   https://lmcs.episciences.org/7124/pdf#page=8
   Compare their Lean 3 development in gebner/hott3, src/hott/types/2_adj/two_adj.lean.
   We contract the last triangle with its first coherence before evaluating
   the second coherence. This avoids comparing two actions of the identity. -/
import types.sigma
open eq equiv function is_trunc sigma sigma.ops
namespace splitid
namespace adjoints
universe variable u
variables {A B : Type.{u}}

/- Naturality along the homotopy itself, followed by cancellation. -/
definition coh (g : B → A) (f : A → B) (h : g ∘ f ~ id) (x : A) :
    h (g (f x)) = ap g (ap f (h x)) :=
  eq.cancel_right (h x) (ap_con_eq_con h (h x))⁻¹ ⬝ ap_compose g f (h x)

definition two_adj (f : A → B) :=
  Σ (g : B → A) (η : g ∘ f ~ id) (ε : f ∘ g ~ id)
    (τ : Π x, ap f (η x) = ε (f x)) (θ : Π y, η (g y) = ap g (ε y)),
    (Π x, coh g f η x ⬝ ap02 g (τ x) = θ (f x)) ×
    (Π y, τ (g y) ⬝ coh f g ε y = ap02 f (θ y))

section
variables {P : A → Type.{u}} (a : Π x, P x)

definition to_fixed (C : Π (b : Π x, P x), (b ~ a) → Type.{u}) :
    (Σ b h, C b h) ≃ C a (homotopy.refl a) :=
begin
  refine sigma_assoc_equiv' C ⬝e sigma_equiv_of_is_contr_left _ (is_contr.mk ⟨a, homotopy.refl a⟩ _),
  intro z, induction z with b h,
  apply homotopy.rec_on_idp_left h, reflexivity
end

definition from_fixed (C : Π (b : Π x, P x), (a ~ b) → Type.{u}) :
    (Σ b h, C b h) ≃ C a (homotopy.refl a) :=
begin
  refine sigma_assoc_equiv' C ⬝e sigma_equiv_of_is_contr_left _ (is_contr.mk ⟨a, homotopy.refl a⟩ _),
  intro z, induction z with b h,
  apply homotopy.rec_on_idp h, reflexivity
end
end

/- At the identity, (g,η), (ε,τ), and (θ,first coherence) are
   successively based homotopies. Only the second coherence remains. -/
definition identity_equiv (X : Type.{u}) :
    two_adj (@id X) ≃ (Π x : X, idpath (idpath x) = idpath (idpath x)) :=
begin
  unfold two_adj,
  refine to_fixed (@id X) _ ⬝e _,
  refine from_fixed (λ x : X, idpath x) _ ⬝e _,
  refine sigma_equiv_sigma_right (λ θ, (sigma.equiv_prod _ _)⁻¹ᵉ) ⬝e _,
  exact from_fixed (λ x : X, idpath (idpath x)) _
end

definition sections (f : A ≃ B) :
    two_adj f ≃ (Π x : A, idpath (idpath x) = idpath (idpath x)) :=
begin
  induction f using rec_on_ua_idp, exact identity_equiv A
end

end adjoints
end splitid

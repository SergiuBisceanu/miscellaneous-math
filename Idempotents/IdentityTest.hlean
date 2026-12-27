/- The two fibres over the identity endomap. -/
import Truncation Top Variation
open eq equiv is_equiv sigma sigma.ops pi function fiber is_trunc pointed
open nat (succ)
namespace splitid

namespace identity
universe variable u
variables {A B X : Type.{u}}

definition retract (X : Type.{u}) : Retr X := ⟨X, id, id, λ x, idp⟩
definition pre (X : Type.{u}) : Pre X := ⟨id, λ x, idp⟩

/- If s ∘ r is invertible, r is an equivalence with inverse s. -/
definition retract_path (d : A ≃ B) (s : B → A) (H : d ∘ s ~ id) :
  retract A = ⟨B, d, s, H⟩ :=
begin
  induction d using rec_on_ua_idp, esimp [compose] at *,
  apply homotopy.rec_on_idp_left H, reflexivity
end

definition invertible_retract (X : Type.{u}) :
  is_contr (Σ r : Retr X, is_equiv (underlying r)) :=
begin
  refine is_contr.mk ⟨retract X, _⟩ _, exact is_equiv_id X,
  intro z, induction z with a h, induction a with Y a,
  induction a with r a, induction a with s H, apply subtype_eq,
  let d := equiv.MK r s H (λ x, inj (equiv.mk _ h) (ap s (H (r x)))),
  exact retract_path d s H
end

/- If f is invertible, each w x lifts uniquely along ap f. -/
definition pre_path (f : X → X) (p : f ~ id) :
  pre X = (⟨f, λ x, ap f (p x)⟩ : Pre X) :=
begin
  apply homotopy.rec_on_idp_left p, reflexivity
end

definition invertible_pre (X : Type.{u}) :
  is_contr (Σ a : Pre X, is_equiv a.1) :=
begin
  refine is_contr.mk ⟨pre X, _⟩ _, exact is_equiv_id X,
  intro z, induction z with a h, induction a with f w, apply subtype_eq,
  let d := λ x, eq_equiv_fn_eq (equiv.mk f h) (f x) x,
  exact pre_path f (λ x, (d x)⁻¹ᵉ (w x))
    ⬝ ap (λ v : I f, (⟨f,v⟩ : Pre X)) (eq_of_homotopy (λ x, to_right_inv (d x) (w x)))
end

/- In the fibre over the identity, invertibility is automatic.
   Both restricted types are contractible. -/
definition pre_fibre (X : Type.{u}) : is_contr (fiber preSplit (pre X)) :=
begin
  let B := λ r : Retr X, is_equiv (underlying r),
  let P := λ r : Retr X, preSplit r = pre X,
  have over_path : Π r, P r → is_contr (B r),
  begin
    intros r p,
    exact is_contr_of_inhabited_prop
      (transport (λ a : Pre X, is_equiv a.1) p⁻¹ (is_equiv_id X)) _
  end,
  let u := (⟨pre X, is_equiv_id X⟩ : Σ a : Pre X, is_equiv a.1),
  let E := fiber.sigma_char preSplit (pre X) ⬝e
    sigma_equiv_sigma_right (λ r, (sigma_equiv_of_is_contr_right
      (λ p : P r, B r) (over_path r))⁻¹ᵉ) ⬝e
    sigma_assoc_equiv' (λ r (p : P r), B r) ⬝e sigma_assoc_comm_equiv P B ⬝e
    sigma_equiv_of_is_contr_left (λ z : Σ r, B r, P z.1) (invertible_retract X),
  exact is_contr_equiv_closed_rev E (is_contr_equiv_closed (subtype_eq_equiv u u)
    (@is_contr_eq _ (invertible_pre X) u u))
end

definition pre_i_fibre (X : Type.{u}) : is_contr (fiber (piQ ∘ (@i X)) (pre X)) :=
  is_contr_equiv_closed_rev
    ((fiber_equiv_of_homotopy (λ z, ap piQ (over_quasi z)) (pre X))⁻¹ᵉ
      ⬝e fiber.equiv_precompose preSplit (split_equiv X) (pre X))
    (pre_fibre X)

definition origin (X : Type.{u}) : Π x : X, two x :=
  λ x, idp

/- Fixing the pre-idempotent leaves a path from the canonical coherence to j. -/
definition quasi_fibre (j : Π x : X, two x) :
  fiber i (⟨pre X, j⟩ : Quasi X) ≃ (origin X = j) :=
begin
  let d := (⟨pre X, j⟩ : Quasi X),
  let u := relative.up (U (@coherence X)) piQ (pre X),
  let w := (fiber.mk d idp : fiber piQ (pre X)),
  refine (fiber_equiv_of_homotopy over_quasi d)⁻¹ᵉ ⬝e
    fiber.equiv_precompose (U coherence) (split_equiv X) d ⬝e
    (relative.up_fiber (U coherence) piQ d)⁻¹ᵉ ⬝e fiber.sigma_char u w ⬝e _,
  let y := (fiber.mk (retract X) idp : fiber preSplit (pre X)),
  let h := is_contr.mk y (@eq_of_is_contr _ (pre_fibre X) y),
  refine sigma_equiv_of_is_contr_left (λ z, u z = w) h ⬝e _,
  exact (eq_equiv_fn_eq (fiber_pr1 J (pre X))⁻¹ᵉ (origin X) j)⁻¹ᵉ
end

definition sections (k : ℕ) (X : Type.{u}) :
  Ω[k] (pointed.Mk (origin X)) ≃ (Π x : X, top k x) :=
  variation.coords k (origin X) ⬝e
    pi_equiv_pi_right (λ x, equiv_of_pequiv ((loopn_succ_in (succ k) (pointed.Mk x)
      ⬝e* loopn_succ_in k (Ω (pointed.Mk x)))⁻¹ᵉ*))

end identity

definition identity_test (k : ℕ) {X : Type} (h : is_trunc_fun (index k) (@i X)) :
  is_contr (Π x : X, top k x) :=
begin
  have H : Π j, is_trunc (index k) (identity.origin X = j),
    from λ j, is_trunc_equiv_closed _ (identity.quasi_fibre j) (h _),
  apply is_contr_equiv_closed (identity.sections k X),
  cases k with n,
  { exact is_contr.mk (identity.origin X) (λ j, @center _ (H j)) },
  { apply is_contr_equiv_closed_rev (equiv_of_pequiv (loopn_succ_in n
      (pointed.Mk (identity.origin X)))),
    exact @is_contr_loop_of_is_trunc n (Ω (pointed.Mk (identity.origin X))) (H _) }
end

end splitid

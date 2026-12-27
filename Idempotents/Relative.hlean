import types.fiber types.trunc
open eq equiv fiber sigma sigma.ops pi function is_trunc is_equiv trunc_index
namespace splitid

/- A section over a base. The two triangles are not required to agree. -/
namespace relative
universe variables l m n
variables {A : Type.{l}} {B : Type.{m}} {C : Type.{n}}

definition bounds (s : A → B) (r : B → A) (e : is_equiv (r ∘ s))
    (k : ℕ₋₂) (h : is_trunc (k.+1) B) :
    is_trunc (k.+1) A × is_trunc_fun k s :=
begin
  let d := equiv.mk (r ∘ s) e,
  have t : is_trunc (k.+1) A, from
    @is_trunc_is_retraction_closed _ _ r
      (is_retraction.mk (s ∘ d⁻¹ᵉ) (to_right_inv d)) (k.+1) h,
  refine prod.mk t _,
  intro b,
  let c := r b,
  let P := λ x : fiber r c, fiber s (point x),
  have z : is_contr (Σ x, P x), from
    is_contr_equiv_closed (fiber_compose_equiv r s c) (is_contr_fiber_equiv d c),
  have g : is_trunc (k.+1) (fiber r c), from
    is_trunc_fiber (k.+1) r c h (@is_trunc_succ A (k.+1) t),
  exact is_trunc_equiv_closed k (fiber_pr1 P (fiber.mk b idp))
    (is_trunc_fiber k pr1 _ (is_trunc_of_is_contr _ k z) g)
end

variables (s : A → B) (r : B → A) (g : B → C)
          (e : r ∘ s ~ id) (h : g ∘ (s ∘ r) ~ g) (c : C)

definition up : fiber (g ∘ s) c → fiber g c :=
  λ a, fiber.mk (s (point a)) (point_eq a)

include h
definition down : fiber g c → fiber (g ∘ s) c :=
  λ b, fiber.mk (r (point b)) (equiv_eq_closed_left c (h (point b))⁻¹ (point_eq b))

include e
definition composite :
    is_equiv (down s r g h c ∘ up s g c) :=
begin
  let d := equiv.mk (r ∘ s) (is_equiv_of_equiv_of_homotopy erfl (λ a, (e a)⁻¹)),
  let j := fiber.sigma_char (g ∘ s) c,
  let E := j ⬝e sigma_equiv_sigma d
    (λ a, equiv_eq_closed_left c (h (s a))⁻¹) ⬝e j⁻¹ᵉ,
  apply is_equiv_of_equiv_of_homotopy E, intro a, reflexivity
end
omit e h

definition up_fiber (b : B) :
    fiber (up s g (g b)) (fiber.mk b idp) ≃ fiber s b :=
  let P := λ x : fiber g (g b), fiber s (point x) in
  fiber.equiv_precompose (@pr1 _ P) (fiber_compose_equiv g s (g b)) (fiber.mk b idp)
  ⬝e fiber_pr1 P (fiber.mk b idp)

include e h
definition truncation (k : ℕ₋₂) (H : is_trunc_fun (k.+1) g) :
    is_trunc_fun (k.+1) (g ∘ s) × is_trunc_fun k s :=
  let L := λ z, bounds (up s g z) (down s r g h z) (composite s r g e h z) k (H z) in
  prod.mk (λ z, prod.pr1 (L z)) (λ b, is_trunc_equiv_closed k (up_fiber s g b)
    (prod.pr2 (L (g b)) (fiber.mk b idp)))

end relative

end splitid

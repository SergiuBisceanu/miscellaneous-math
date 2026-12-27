/- Lifting loops in an idempotence witness along a connected endomap. -/
import Maps homotopy.connectedness
open eq equiv function sigma sigma.ops pi is_trunc is_conn trunc
namespace splitid

universe variables u v
variables {X : Type.{u}} {Y : Type.{v}}

definition witness_two {x y : X} (p : x = y) : (p = p) ≃ two y :=
by induction p; reflexivity

definition witness_two_idp {x y : X} (p : x = y) : witness_two p idp = idp :=
by induction p; reflexivity

definition witness_two_ap (f : X → Y) {x y : X} (p : x = y) (l : p = p) :
  witness_two (ap f p) (ap (ap f) l) = ap (ap f) (witness_two p l) :=
by induction p; reflexivity

definition witness_three {x y : X} (p : x = y) :
  (idpath p = idpath p) ≃ three y :=
by induction p; reflexivity

definition witness_three_idp {x y : X} (p : x = y) : witness_three p idp = idp :=
by induction p; reflexivity

definition witness_three_ap (f : X → Y) {x y : X} (p : x = y)
  (l : idpath p = idpath p) :
  witness_three (ap f p) (ap (ap (ap f)) l) = ap (ap (ap f)) (witness_three p l) :=
by induction p; reflexivity

section
variables (f : X → X) (w : I f) (j : J ⟨f,w⟩) (h : is_conn 0 X)
include j h

/- For a family of sets equivalent to P ∘ f, any section over f extends.
   Coherence supplies agreement at f x. Connectedness extends it to x. -/
definition lift_over (P D : X → Type.{v}) (e : Π x, D x ≃ P (f x))
  (t : Π x, is_set (D x)) (d : Π x, D (f x)) :
  Σ l : Π x, D x, Π x, l (f x) = d x :=
begin
  let a := (λ x, e (f x) (d x) : Π x, P (f (f x))),
  let l := (λ x, (e x)⁻¹ᵉ (transport P (w x) (a x)) : Π x, D x),
  let F := (λ z, l (f z) = d z),
  have agree : Π x, F (f x),
  begin
    intro x,
    have k : ap (f ∘ f) (w x) = w (f (f x)),
      from ap_compose f f (w x) ⬝ ap02 f (j x) ⬝ j (f x),
    apply inj (e (f (f x))),
    exact to_right_inv (e (f (f x))) _
      ⬝ ap (λ p, transport P p (a (f (f x)))) k⁻¹
      ⬝ tr_ap P (f ∘ f) (w x) (a (f (f x)))
      ⬝ tr_eq_of_pathover (apd a (w x))
  end,
  refine ⟨l, _⟩, intro x,
  let r := merely_of_minus_one_conn (@is_conn_eq -1 X (f x) x h),
  exact @trunc.rec -1 (f x = x) (λ z, F x)
    (λ z, @is_trunc_eq _ -1 (t (f x)) _ _)
    (λ p, transport F p (agree x)) r
end

definition lift_witness (t : is_trunc 2 X) (d : Π x, w (f x) = w (f x)) :
  Σ l : Π x, w x = w x, Π x, l (f x) = d x :=
  lift_over f w j h two (λ x, w x = w x) (λ x, witness_two (w x))
    (λ x, @is_trunc_eq _ 0 (@is_trunc_eq _ 1 t _ _) _ _) d

definition lift_witness2 (t : is_trunc 3 X)
  (d : Π x, idpath (w (f x)) = idpath (w (f x))) :
  Σ l : Π x, idpath (w x) = idpath (w x), Π x, l (f x) = d x :=
  lift_over f w j h three (λ x, idpath (w x) = idpath (w x))
    (λ x, witness_three (w x))
    (λ x, @is_trunc_eq _ 0 (@is_trunc_eq _ 1 (@is_trunc_eq _ 2 t _ _) _ _) _ _) d
end

end splitid

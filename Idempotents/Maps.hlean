/- The two maps of Shulman, using the sequence of Definition 9.1. -/
import Fibres Split function

open eq equiv fiber sigma sigma.ops pi function sum is_trunc
namespace splitid

universe variable u
variables {X T : Type.{u}}

definition V (q : Quasi X) : Retr X := split q.1.1 q.1.2 q.2
definition Idem (X : Type.{u}) := Cone ((U (@coherence X)) ∘ V)
definition i : Idem X → Quasi X := proj0 coherence V
definition q (b : X) : Quasi X := q0 coherence b

definition pre_at_constant (b : X) : fiber (piQ ∘ i) (piQ (q b)) ≃ two b :=
  pre_fiber coherence V (λ d, idp) b

definition quasi_at_constant (b : X) :
  fiber i (q b) ≃ (Σ h : X → three b, h b = idp) :=
  quasi_pointed coherence V (λ d, idp) b

definition forget {A : Type} {g : A → Quasi X} {d : Quasi X}
  (a : fiber g d) : fiber (piQ ∘ g) (piQ d) :=
  fiber.mk (point a) (ap piQ (point_eq a))

definition extra [reducible] (T : Type.{u}) := poly_unit.{u} ⊎ T
definition marked [reducible] (b : T) : extra T := inr b

definition pre_extra (b : T) :
  fiber (piQ ∘ i) (piQ (q (marked b))) ≃ two b :=
  pre_at_constant (marked b) ⬝e two_inr b

definition quasi_extra (b : T) :
  fiber i (q (marked b)) ≃ (T → three b) :=
  quasi_fiber coherence V (λ d, idp) (marked b) ⬝e
    diag_extra T (idpath (idpath (marked b))) ⬝e arrow_equiv_arrow_right T (three_inr b)

end splitid

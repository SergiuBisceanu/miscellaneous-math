/- The top loop group as a local system. -/
import LiftWitness
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc
namespace splitid

namespace monodromy
section
variables {X : Type} {P : X → Type} (t : Π x, P x)
definition L [reducible] (x : X) := t x = t x
variables (f : X → X) (F : Π x, L t x → L t (f x))

definition commute_transport {x y : X} (u : x = y) (l : L t x) :
    transport (L t) (ap f u) (F x l) = F y (transport (L t) u l) :=
  by induction u; reflexivity

definition stable (a : Π x, L t (f x)) {x y : X} (u : x = y) :
    transport (L t) (ap f u) (a x) = a y :=
  by induction u; reflexivity

/- For a section a of the pullback along f, F(a) descends once more.
   At each point of the image it is both fixed and inverted. -/
definition kill (hf : Π x l, F x l⁻¹ = (F x l)⁻¹)
    (w : I f) (j : J ⟨f,w⟩) (conn : is_conn 0 X) (sets : Π x, is_set (L t x))
    (b : X) (inv : Σ p : b = b, Π l : L t b, transport (L t) p l = l⁻¹)
    (free : Π l : L t b, l = l⁻¹ → l = idp)
    (a : Π x, L t (f x)) (x : X) : F (f x) (a x) = idp :=
begin
  let d := lift_over f w j conn (L t) (λ z, L t (f z)) (λ z, erfl)
    (λ z, sets (f z)) (λ z, F (f z) (a z)),
  have free_at : Π (y : X) (l : L t y), l = l⁻¹ → l = idp,
  begin
    intro y, intros l r,
    induction merely_of_minus_one_conn (@is_conn_eq -1 X b y conn) with p,
    induction p, exact free l r
  end,
  have H : Π (y : X) (l : L t y), d.1 y = F y l → F y l = idp,
  begin
    intro y, intros l r,
    induction merely_of_minus_one_conn (@is_conn_eq -1 X b y conn) with p,
    induction p, apply free_at,
    exact r⁻¹ ⬝ (stable t f d.1 inv.1)⁻¹ ⬝ ap (transport (L t) (ap f inv.1)) r
      ⬝ commute_transport t f F inv.1 l ⬝ ap (F b) (inv.2 l) ⬝ hf b l
  end,
  exact H (f x) (a x) (d.2 x)
end
end
end monodromy
end splitid

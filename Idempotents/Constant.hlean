/- The fibre over a constant endomap.  No choice of coherence is used. -/
import types.fiber prop_trunc
open eq equiv sigma sigma.ops fiber pi is_trunc function

namespace splitid
universe variable u

definition Body (X Y : Type.{u}) :=
  Σ(r : X → Y) (s : Y → X), Π a, r (s a) = a

definition Retr (X : Type.{u}) := Σ(Y : Type.{u}), Body X Y

variables {X : Type.{u}}

definition underlying (t : Retr X) : X → X := t.2.2.1 ∘ t.2.1

definition onePath (a : poly_unit.{u}) : poly_unit.star = a :=
by induction a; reflexivity

definition unitSplit (z : X) : Retr X :=
  ⟨poly_unit, (λ x, poly_unit.star), (λ x, z), onePath⟩

/- A retract whose composite is constant has centre r b. -/
definition contractImage (b : X) (t : Retr X)
  (p : underlying t = (λ x, b)) : is_contr t.1 :=
begin
  induction t with Y d, induction d with r d, induction d with s H,
  exact is_contr.mk (r b)
    (λ a, (ap r (ap10 p (s a)))⁻¹ ⬝ ap r (ap s (H a)) ⬝ H a)
end

/- Univalence lets us replace a contractible image by the unit type. -/
definition oneContr : is_contr poly_unit.{u} :=
  is_contr.mk poly_unit.star onePath

definition uniqueImage : is_contr (Σ(Y : Type.{u}), is_contr Y) :=
begin
  apply is_contr.mk ⟨poly_unit, oneContr⟩,
  intro t, apply sigma_eq (ua (equiv_of_is_contr oneContr t.2)),
  apply is_prop.elimo
end

definition unitBody (X : Type.{u}) : X ≃ Body X poly_unit.{u} :=
  let hr : is_contr (X → poly_unit.{u}) :=
    is_contr.mk (λ x, poly_unit.star) (λ r, eq_of_homotopy (λ x, onePath (r x))) in
  let hh : is_contr (Π a : poly_unit.{u}, poly_unit.star = a) :=
    is_contr_of_inhabited_prop onePath _ in
  let hs : X ≃ (poly_unit.{u} → X) :=
    equiv.MK (λ z a, z) (λ s, s poly_unit.star)
             (λ s, eq_of_homotopy (λ a, ap s (onePath a))) (λ x, idp) in
  hs ⬝e
    (sigma_equiv_of_is_contr_right
      (λ x : poly_unit.{u} → X, Π a : poly_unit.{u}, poly_unit.star = a) (λ x, hh))⁻¹ᵉ ⬝e
    (sigma_equiv_of_is_contr_left
      (λ r : X → poly_unit.{u}, Σ s : poly_unit.{u} → X, Π a, r (s a) = a) hr)⁻¹ᵉ

definition Marked (X : Type.{u}) := Σ(t : Retr X), is_contr t.1

definition mark (X : Type.{u}) : X ≃ Marked X :=
  unitBody X ⬝e
  (sigma_equiv_of_is_contr_left
    (λ d : Σ(Y : Type.{u}), is_contr Y, Body X d.1) uniqueImage)⁻¹ᵉ ⬝e
  sigma_assoc_comm_equiv (λ Y : Type.{u}, is_contr Y) (Body X)

end splitid

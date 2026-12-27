/- The next equation reads the same loop at every coordinate. -/
import Pre Diagonal

open eq equiv is_equiv is_trunc sigma sigma.ops pi fiber function
namespace splitid

universe variable u
variables {X : Type.{u}}

definition J [reducible] (d : Pre X) := Π x, ap d.1 (d.2 x) = d.2 (d.1 x)
definition Quasi [reducible] (X : Type.{u}) := Σ d : Pre X, J d
definition over [reducible] (j : Π z : X, J (base z)) (z : X) : Quasi X := ⟨base z, j z⟩
definition three [reducible] (b : X) := idpath (idpath b) = idpath (idpath b)

definition lift_eq {A : Type} {B : A → Type} (x y : Σ a, B a) :
  (x = y) ≃ (Σ p : x.1 = y.1, transport B p x.2 = y.2) :=
sigma_eq_equiv x y ⬝e sigma_equiv_sigma_right (λ p, pathover_equiv_tr_eq p x.2 y.2)

definition readJ (j : Π z : X, J (base z)) (b : X) (w : fiber base (base b)) :
  J (base b) := transport J (point_eq w) (j (point w))

definition next_fiber (j : Π z : X, J (base z)) (b : X) :
  fiber (over j) (over j b) ≃ (Σ w : fiber base (base b), readJ j b w = j b) :=
begin
  refine fiber.sigma_char (over j) (over j b) ⬝e _,
  refine sigma_equiv_sigma_right (λ z, lift_eq (over j z) (over j b)) ⬝e _,
  refine sigma_assoc_equiv' (λ z p, transport J p (j z) = j b) ⬝e _,
  exact sigma_equiv_sigma_left' (fiber.sigma_char base (base b))⁻¹ᵉ
end

definition moveJ (b : X) (w : I (c b)) (p : e b = w) (j : J (base b)) (x : X) :
  transport J (ap (λ v : I (c b), (⟨c b, v⟩ : Pre X)) p) j x =
    (ap_constant (w x) b ⬝ j x) ⬝ apd10 p b :=
by induction p; exact (idp_con (j x))⁻¹

definition at_vertical (j : Π z : X, J (base z)) (b : X) (l : two b) :
  readJ j b (vertical b l) = (λ x, j b x ⬝ l) :=
begin
  let p := (eq_of_homotopy (λ x, l) : e b = e b),
  apply eq_of_homotopy, intro x,
  exact moveJ b (e b) p (j b) x ⬝
    (idp_con (j b x) ◾ apd10_eq_of_homotopy (λ y, l) b)
end

definition translate (j : Π z : X, J (base z)) (b : X) (l : two b) :
  (readJ j b (vertical b l) = j b) ≃
  ((diag l : X → two b) = diag (idpath (idpath b))) :=
begin
  refine equiv_eq_closed_left (j b) (at_vertical j b l) ⬝e _,
  refine pi.eq_equiv_homotopy (λ x, j b x ⬝ l) (j b) ⬝e _,
  refine pi_equiv_pi_right (λ x, (eq_equiv_con_eq_con_left (j b x) l idp)⁻¹ᵉ) ⬝e _,
  exact pi.homotopy_equiv_eq (diag l) (diag idp)
end

definition diagonal_model (j : Π z : X, J (base z)) (b : X) :
  fiber (over j) (over j b) ≃
  fiber (diag : two b → X → two b) (diag idp) :=
begin
  refine next_fiber j b ⬝e _,
  refine (sigma_equiv_sigma_left' (representative b))⁻¹ᵉ ⬝e _,
  refine sigma_equiv_sigma_right (translate j b) ⬝e _,
  exact (fiber.sigma_char _ _)⁻¹ᵉ
end

definition pointed_model (j : Π z : X, J (base z)) (b : X) :
  fiber (over j) (over j b) ≃ (Σ h : X → three b, h b = idp) :=
diagonal_model j b ⬝e diagonal_fiber b (idpath (idpath b))

end splitid

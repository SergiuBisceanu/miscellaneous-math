/- The pre-idempotent fibre of a constant map, with its representatives. -/
import types.equiv types.fiber

open eq equiv is_equiv is_trunc sigma sigma.ops pi fiber function
namespace splitid

universe variable u
variables {X : Type.{u}}

definition I [reducible] (f : X → X) := Π x, f (f x) = f x
definition Pre [reducible] (X : Type.{u}) := Σ f : X → X, I f
definition c [reducible] (z : X) : X → X := λ x, z
definition e [reducible] (z : X) : I (c z) := λ x, idp
definition base [reducible] (z : X) : Pre X := ⟨c z, e z⟩
definition two [reducible] (b : X) := idpath b = idpath b

/- Vary the target g before path induction. At reflexivity only the left unit law remains. -/
definition reduceI (z : X) {g : X → X} (p : c z = g) (j : I g) :
  (e z =[p; I] j) ≃ (Π x, ap10 p x = ap10 p (g x) ⬝ j x) :=
begin
  induction p,
  exact pathover_equiv_tr_eq idp (e z) j ⬝e pi.eq_equiv_homotopy (e z) j ⬝e
    pi_equiv_pi_right (λ x, equiv_eq_closed_right idp (idp_con (j x))⁻¹)
end

definition K [reducible] (z b : X) := X → (z = b)
definition Raw [reducible] (b : X) := Σ (z : X) (k : K z b), Π x, k x = k b

definition unpack (b : X) : fiber base (base b) ≃ Raw b :=
begin
  refine fiber.sigma_char base (base b) ⬝e _,
  apply sigma_equiv_sigma_right, intro z,
  refine sigma_eq_equiv (base z) (base b) ⬝e _,
  apply sigma_equiv_sigma (pi.eq_equiv_homotopy (c z) (c b)), intro p,
  exact reduceI z p (e b)
end

definition vertical (b : X) (l : two b) : fiber base (base b) :=
  fiber.mk b (ap (λ w : I (c b), (⟨c b, w⟩ : Pre X))
             (eq_of_homotopy (λ x, l) : e b = e b))

definition coordinates (b : X) (w : I (c b)) (p : e b = w) :
  (sigma_equiv_sigma (pi.eq_equiv_homotopy (c b) (c b))
    (λ k, reduceI b k w) (sigma_eq_equiv (base b) (⟨c b, w⟩ : Pre X)
      (ap (λ v : I (c b), (⟨c b, v⟩ : Pre X)) p)) :
    Σ k : K b b, Π x, k x = k b ⬝ w x)
   = ⟨e b, λ x, apd10 p x ⬝ (idp_con (w x))⁻¹⟩ :=
by induction p; reflexivity

definition unpack_vertical (b : X) (l : two b) :
  unpack b (vertical b l) = ⟨b, e b, λ x, l⟩ :=
begin
  let p := (eq_of_homotopy (λ x, l) : e b = e b),
  refine ap (λ k, (⟨b,k⟩ : Raw b)) (coordinates b (e b) p) ⬝ _,
  apply ap (λ h, (⟨b,e b,h⟩ : Raw b)),
  apply eq_of_homotopy, intro x,
  exact apd10_eq_of_homotopy (λ y, l) x
end

/- Separate k b from the other values. -/
definition Expanded [reducible] (b : X) (z : X) (q : z = b) :=
  Σ (k : K z b) (h : Π x, k x = q), q = k b

definition expand (b : X) :
  Raw b ≃ (Σ (z : X) (q : z = b), Expanded b z q) :=
begin
  fapply equiv.MK,
  { exact λ a, ⟨a.1, a.2.1 b, a.2.1, a.2.2, idp⟩ },
  { exact λ a, ⟨a.1, a.2.2.1, λ x, a.2.2.2.1 x ⬝ a.2.2.2.2⟩ },
  { intro a, induction a with z a, induction a with q a,
    induction a with k a, induction a with h r,
    cases r, reflexivity },
  { intro a, induction a with z a, induction a, reflexivity }
end

definition cancel_z (b : X) :
  Expanded b b idp ≃ (Σ (z : X) (q : z = b), Expanded b z q) :=
(sigma_sigma_eq_left b (Expanded b))⁻¹ᵉ

/- The remaining path is r followed by h evaluated at b. -/
definition read (b : X) (w : Expanded b b idp) : two b :=
  w.2.2 ⬝ w.2.1 b

definition center_rows (b : X) :
  is_contr (Σ (k : K b b), Π x, k x = idp) :=
  is_contr_equiv_closed
    (sigma_equiv_sigma_right (λ k, pi.eq_equiv_homotopy k (e b)))
    (is_contr_sigma_eq' (e b))

definition row (b : X) : two b ≃ Expanded b b idp :=
begin
  let M := (Σ (k : K b b), Π x, k x = idp),
  let w := (⟨e b, λ x, idp⟩ : M),
  let H := is_contr.mk w (@eq_of_is_contr _ (center_rows b) w),
  exact (sigma_assoc_equiv_of_is_contr_left (λ v : M, idpath b = v.1 b) H)⁻¹ᵉ
end

definition row_read (b : X) (l : two b) : read b (row b l) = l := idp

definition read_equiv (b : X) : Expanded b b idp ≃ two b :=
equiv.mk (read b) (@is_equiv.cancel_right _ _ _ (row b) _ (read b)
  (is_equiv_of_equiv_of_homotopy erfl (λ l, (row_read b l)⁻¹)))

definition decode (b : X) : fiber base (base b) ≃ two b :=
  unpack b ⬝e expand b ⬝e (cancel_z b)⁻¹ᵉ ⬝e read_equiv b

definition decode_vertical (b : X) (l : two b) :
  decode b (vertical b l) = l :=
begin
  let a := (⟨e b, λ x, l, idp⟩ : Expanded b b idp),
  have p : expand b (unpack b (vertical b l)) = cancel_z b a,
    from ap (expand b) (unpack_vertical b l),
  exact ap (read b) (ap (to_inv (cancel_z b)) p ⬝ to_left_inv (cancel_z b) a)
         ⬝ idp_con l
end

/- The inverse keeps the split object fixed. -/
definition representative (b : X) : two b ≃ fiber base (base b) :=
equiv.mk (vertical b) (@is_equiv.cancel_left _ _ _ (decode b) _ (vertical b)
  (is_equiv_of_equiv_of_homotopy erfl (λ l, (decode_vertical b l)⁻¹)))

end splitid

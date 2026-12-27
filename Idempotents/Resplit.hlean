/- Reconstructing a retract from its pre-idempotent. -/
import Sharp

open eq equiv sigma sigma.ops pi function
namespace splitid

universe variable u
variables {X Y Z : Type.{u}}

namespace comparison

/- A change of image type preserves a retract if it respects both maps
   and the specified homotopy. -/
definition retract_eq (r : X → Y) (s : Y → X) (H : r ∘ s ~ id)
  (d : Y ≃ Z) (t : X → Z) (v : Z → X) (G : t ∘ v ~ id)
  (P : d ∘ r ~ t) (Q : s ~ v ∘ d)
  (C : Π y, ap d (H y) = P (s y) ⬝ ap t (Q y) ⬝ G (d y)) :
  (⟨Y, r, s, H⟩ : Retr X) = ⟨Z, t, v, G⟩ :=
begin
  induction d using rec_on_ua_idp, esimp [compose] at *,
  induction P using homotopy.rec_on_idp,
  induction Q using homotopy.rec_on_idp,
  apply ap (λ K : r ∘ s ~ id, (⟨Y,r,s,K⟩ : Retr X)),
  apply eq_of_homotopy, intro y,
  exact (ap_id (H y))⁻¹ ⬝ C y ⬝ idp_con (G y)
end

/- The square determined by a path of pre-idempotents. -/
definition square {a b : Pre X} (p : a = b) :
  Σ k : a.1 ~ b.1, Π x, a.2 x ⬝ k x = k (a.1 x) ⬝ (ap b.1 (k x) ⬝ b.2 x) :=
by induction p; exact ⟨λ x, idp, λ x, (idp_con _ ⬝ idp_con (a.2 x))⁻¹⟩

/- Naturality of G simplifies the right side of the square after applying t. -/
definition shift (t : X → Z) (v : Z → X) (G : t ∘ v ~ id)
  {x y : X} (p : x = v (t y)) :
  ap t (ap (v ∘ t) p ⬝ ap v (G (t y))) = G (t x) ⬝ ap t p :=
by cases p; exact ap02 t (idp_con _) ⬝ (ap_compose t v (G (t y)))⁻¹
  ⬝ natural (t ∘ v) G (t y)

definition compare (r : X → Y) (s : Y → X) (H : r ∘ s ~ id)
  (t : X → Z) (v : Z → X) (G : t ∘ v ~ id)
  (k : s ∘ r ~ v ∘ t)
  (S : Π x, ap s (H (r x)) ⬝ k x = k (s (r x)) ⬝ (ap (v ∘ t) (k x) ⬝ ap v (G (t x)))) :
  (⟨Y, r, s, H⟩ : Retr X) = ⟨Z, t, v, G⟩ :=
begin
  let h := t ∘ s,
  let P := (λ x, ap t (k x) ⬝ G (t x) : h ∘ r ~ t),
  let Q := (λ y, (ap s (H y))⁻¹ ⬝ k (s y) : s ~ v ∘ h),
  /- It suffices to check compatibility at r x, then transport along H y. -/
  have agree : Π y, ap h (H y) = P (s y),
  begin
    have L : Π x, ap h (H (r x)) = P (s (r x)),
    begin
      intro x, refine ap_compose t s (H (r x)) ⬝ _,
      apply eq.cancel_right (ap t (k x)),
      exact (ap_con t _ _)⁻¹ ⬝ ap02 t (S x) ⬝ ap_con t _ _
        ⬝ whisker_left _ (shift t v G (k x)) ⬝ !con.assoc⁻¹
    end,
    intro y, exact H y ▸ L (s y)
  end,
  let d := equiv.MK h (r ∘ v) (λ z, P (v z) ⬝ G z)
             (λ y, (ap r (Q y))⁻¹ ⬝ H y),
  apply retract_eq r s H d t v G P Q, intro y,
  have L : ap t (Q y) = (P (s y))⁻¹ ⬝ ap t (k (s y)),
    from ap_con t _ _ ⬝ whisker_right _
      (ap_inv t _ ⬝ inverse2 ((ap_compose t s (H y))⁻¹ ⬝ agree y)),
  exact agree y ⬝ (whisker_right (G (d y)) (whisker_left _ L ⬝ con_inv_cancel_left _ _))⁻¹
end

end comparison

/- Equal pre-idempotents determine equal retracts. -/
definition eq_of_preSplit (a b : Retr X) (p : preSplit a = preSplit b) : a = b :=
begin
  induction a with Y a, induction a with r a, induction a with s H,
  induction b with Z b, induction b with t b, induction b with v G,
  exact comparison.compare r s H t v G (comparison.square p).1 (comparison.square p).2
end

/- Shulman, Theorem 6.2. -/
definition resplit (r : Retr X) : V (U coherence r) = r :=
  eq_of_preSplit _ _ (pre_preserved (U coherence r))

end splitid

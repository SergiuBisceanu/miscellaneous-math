import Resplit Relative
open eq equiv fiber sigma sigma.ops pi function is_trunc is_equiv trunc_index
namespace splitid

universe variable u
variables {X : Type.{u}}

/- In a loop space it suffices to check loops at reflexivity. -/
definition lower (k : ℕ₋₂) (x : X) (h : is_trunc (k.+1) (two x)) :
    is_trunc (k.+2) (x = x) :=
  is_trunc_succ_of_is_trunc_loop (minus_one_le_succ k)
    (λ p, is_trunc_equiv_closed (k.+1) (eq_equiv_con_eq_con_left p idp idp) h)

definition pre_lower (k : ℕ₋₂) (h : is_trunc_fun (k.+1) (piQ ∘ (@i X))) :
    is_trunc (k.+2.+1) X :=
  is_trunc_succ_of_is_trunc_loop (minus_one_le_succ (k.+1))
    (λ x, lower k x (is_trunc_equiv_closed (k.+1) (pre_at_constant x) (h (piQ (q x)))))

definition quasi_lower (k : ℕ₋₂) (h : is_trunc_fun (k.+1) (@i (extra X))) :
    is_trunc (k.+2.+2) X :=
begin
  apply is_trunc_succ_of_is_trunc_loop (minus_one_le_succ (k.+2)), intro x,
  have t : is_trunc (k.+1) (X → three x), from
    is_trunc_equiv_closed (k.+1) (quasi_extra x) (h (q (marked x))),
  have u : is_trunc (k.+1) (three x), from
    @is_trunc_is_retraction_closed _ _ (λ f : X → three x, f x)
      (is_retraction.mk (λ a z, a) (λ a, idp)) (k.+1) t,
  exact lower (k.+1) x (lower k (idpath x) u)
end

definition trunc_piQ (k : ℕ₋₂) (h : is_trunc (k.+2.+1) X) :
    is_trunc_fun (k.+1) (@piQ X) :=
begin
  intro p,
  apply is_trunc_equiv_closed_rev (k.+1) (fiber_pr1 J p),
  apply is_trunc_pi
end

/- Cycling the sequence gives an equivalence over quasi-idempotents. -/
definition split_equiv (X : Type.{u}) : Idem X ≃ Retr X :=
  (rotate (U (@coherence X)) V)⁻¹ᵉ ⬝e
    equiv.mk _ (first_equiv _ resplit)

definition over_quasi (z : Idem X) :
    U coherence (split_equiv X z) = i z :=
  ap i (to_right_inv (rotate (U coherence) V) z)

definition back (d : Quasi X) : Idem X := (split_equiv X)⁻¹ᵉ (V d)
definition back_i (z : Idem X) : back (i z) = z :=
  ap (split_equiv X)⁻¹ᵉ (ap V (over_quasi z)⁻¹ ⬝ resplit (split_equiv X z))
    ⬝ to_left_inv (split_equiv X) z
definition back_pre (d : Quasi X) : piQ (i (back d)) = piQ d :=
  ap piQ ((over_quasi (back d))⁻¹ ⬝ ap (U coherence) (to_right_inv (split_equiv X) (V d)))
    ⬝ pre_preserved d

definition upper (k : ℕ₋₂) (h : is_trunc (k.+2.+1) X) :
    is_trunc_fun (k.+1) (piQ ∘ (@i X)) × is_trunc_fun k (@i X) :=
  relative.truncation i back piQ back_i back_pre k (trunc_piQ k h)

definition forget_all (d : Quasi X) :
    Σ t : fiber (piQ ∘ i) (piQ d), Π a : fiber i d, forget a = t :=
begin
  let W := relative.up (@i X) piQ (piQ d),
  let R := relative.down i back piQ back_pre (piQ d),
  let E := equiv.mk (R ∘ W) (relative.composite i back piQ back_i back_pre (piQ d)),
  have commutes : Π a : fiber i d, W (forget a) = fiber.mk d idp,
  begin
    intro a, induction a with z p,
    apply fiber_eq p, reflexivity
  end,
  exact ⟨E⁻¹ᵉ (R (fiber.mk d idp)),
    λ a, (to_left_inv E (forget a))⁻¹ ⬝ ap E⁻¹ᵉ (ap R (commutes a))⟩
end

definition pre_levels (k : ℕ₋₂) (X : Type.{u}) :
    is_trunc_fun (k.+1) (piQ ∘ (@i X)) ↔ is_trunc (k.+2.+1) X :=
  iff.intro (pre_lower k) (λ h, prod.pr1 (upper k h))

definition quasi_levels (k : ℕ₋₂) (X : Type.{u}) :
    is_trunc_fun (k.+1) (@i (extra X)) ↔ is_trunc (k.+2.+2) X :=
  iff.intro (quasi_lower k)
    (λ h, prod.pr2 (upper (k.+1) (@sum.is_trunc_sum (k.+2) _ X
      (is_trunc_of_is_contr _ _ oneContr) h)))

definition quasi_embedding_iff (X : Type.{u}) :
    is_embedding (@i (extra X)) ↔ is_trunc 2 X :=
  iff.intro (λ h, quasi_lower -2 (@is_prop_fiber_of_is_embedding _ _ i h))
    (λ h, @is_embedding_of_is_prop_fiber _ _ i (iff.mpr (quasi_levels -2 X) h))

/- The bottom degree is equivalence. -/
theorem pre_classification (n : ℕ₋₂) (X : Type.{u}) :
    is_trunc_fun n (piQ ∘ (@i X)) ↔ is_trunc (n.+2) X :=
begin
  induction n with k,
  { exact iff.intro (λ h, set_of_pre_equiv (@is_equiv_of_is_contr_fun _ _ _ h))
      (λ h, @is_contr_fiber_of_is_equiv _ _ (piQ ∘ i) (@pre_equiv X h)) },
  { exact pre_levels k X }
end

theorem quasi_classification (n : ℕ₋₂) (X : Type.{u}) :
    is_trunc_fun n (@i (extra X)) ↔ is_trunc (n.+2.+1) X :=
begin
  induction n with k,
  { exact iff.intro (λ h, one_of_i_extra_equiv (@is_equiv_of_is_contr_fun _ _ _ h))
      (λ h, @is_contr_fiber_of_is_equiv _ _ i (iff.mpr (i_extra_equiv_iff X) h)) },
  { exact quasi_levels k X }
end

theorem quasi_upper (n : ℕ₋₂) (X : Type.{u}) (h : is_trunc (n.+2.+1) X) :
    is_trunc_fun n (@i X) :=
  prod.pr2 (upper n h)

/- Two points separated by a map to the booleans suffice on X itself. -/
namespace separated
open bool
variables (d : X → bool) (s : bool → X) (p : d ∘ s ~ id)
include p

definition spread (b : X) (l : three b) :
    Σ h : X → three b, h (s ff) = idp :=
  let v := (bool.rec idp l : bool → three b) in
  ⟨v ∘ d, ap v (p ff)⟩

definition test (b : X) : fiber i (q b) ≃
    (Σ h : X → three b, h (s ff) = idp) :=
  quasi_fiber coherence V (λ t, idp) b ⬝e
    diagonal_fiber (s ff) (idpath (idpath b))

definition lower_at (k : ℕ₋₂) (h : is_trunc_fun (k.+1) (@i X)) (b : X) :
    is_trunc (k.+1) (three b) :=
  @is_trunc_is_retraction_closed _ _ (λ w : Σ g : X → three b, g (s ff) = idp, w.1 (s tt))
    (is_retraction.mk (spread d s p b)
      (λ l, ap (bool.rec idp l : bool → three b) (p tt)))
    (k.+1) (is_trunc_equiv_closed (k.+1) (test d s p b) (h (q b)))

definition bottom (h : is_equiv (@i X)) : is_trunc 1 X :=
begin
  apply iff.mpr (is_trunc_iff_is_contr_loop_succ 1 X), intro b,
  apply is_contr.mk (idpath (idpath b)), intro l,
  let v := (bool.rec idp l : bool → two b),
  exact (ap v (p ff))⁻¹ ⬝ constant_of_i_equiv h b (v ∘ d) (s ff) (s tt) ⬝ ap v (p tt)
end

theorem classification (n : ℕ₋₂) :
    is_trunc_fun n (@i X) ↔ is_trunc (n.+2.+1) X :=
begin
  refine iff.intro _ (quasi_upper n X),
  induction n with k,
  { exact λ h, bottom d s p (@is_equiv_of_is_contr_fun _ _ _ h) },
  { intro h, apply is_trunc_succ_of_is_trunc_loop (minus_one_le_succ (k.+2)), intro x,
    exact lower (k.+1) x (lower k (idpath x) (lower_at d s p k h x)) }
end
end separated

end splitid

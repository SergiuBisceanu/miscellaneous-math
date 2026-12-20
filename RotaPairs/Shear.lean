import RotaPairs.Vanish
import RotaPairs.Switch
import RotaPairs.Equivariance
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-!
# Splitting off a transposition by a shear

Write c for the image of b, and replace the second occurrence of a by c.
The resulting array has three occurrences of c. Adding the coordinate
vector at a to the vector at c preserves the signed completion sum.
The linear part of this identity relates three arrays with their original
multiplicities. Two recover the original weight, and the third splits
off the transposition of a and b.
-/

namespace RotaPairs

open Equiv Matrix Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Additivity in a single cell, which is not overwritten by later rows. -/
private theorem potential_add_cell (is : List ι) (j k : ι) (hk : k ∉ is)
    (F : (ι → ℤ) → Table ι ℤ)
    (h : ∀ u l r t, F u l r t = if l = j ∧ t = k then u r else F 0 l r t)
    (u v : ι → ℤ) :
    potential is (F (u + v)) = potential is (F u) + potential is (F v) := by
  induction is generalizing F with
  | nil =>
    have hs (x : ι → ℤ) : score (F x) =
        ((F 0 j).updateCol k x).det * ∏ l ∈ univ \ {j}, (F 0 l).det := by
      have hj : F x j = (F 0 j).updateCol k x := by
        ext r t
        rw [h x, updateCol_apply]
        simp
      unfold score
      rw [prod_eq_mul_prod_diff_singleton (mem_univ j), hj]
      congr 1
      refine prod_congr rfl fun l hl => ?_
      have hlj : l ≠ j := by simpa using hl
      have he : F x l = F 0 l := by
        ext r t
        rw [h x, if_neg (fun h => hlj h.1)]
      rw [he]
    simp only [potential_nil, hs, det_updateCol_add, add_mul]
  | cons i is ih =>
    obtain ⟨hki, hk'⟩ : k ≠ i ∧ k ∉ is := by simpa using hk
    simp only [potential_cons, signedStep, ← sum_add_distrib]
    apply Fintype.sum_congr
    intro σ
    rw [← mul_add]
    congr 1
    apply ih hk' (fun x => place (F x) i 1 σ)
    intro x l r t
    by_cases ht : t = i
    · simp [ht, hki.symm, place_here]
    · rw [place_elsewhere _ ht, place_elsewhere _ ht, h x]

private def unitVec (x : ι) : ι → ℤ := Pi.single x 1

/-- The three free cells stand at (first,c), (second,b), and
(second,π⁻¹(a)), where π(b) = c. -/
private def triple (first i a c : ι) (π : Perm ι) (u v z : ι → ℤ) : Table ι ℤ :=
  fun j => ((0 : Matrix ι ι ℤ).updateCol first (if j = c then u else unitVec j)).updateCol i
    (if π j = c then v else if π j = a then z else unitVec (π j))

private theorem triple_add (first i a c : ι) (π : Perm ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) (hac : a ≠ c) :
    let T := fun u v z => potential is (triple first i a c π u v z)
    (∀ u v z t, T (u + t) v z = T u v z + T t v z) ∧
    (∀ u v z t, T u (v + t) z = T u v z + T u t z) ∧
    (∀ u v z t, T u v (z + t) = T u v z + T u v t) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨hfi, hf⟩, hi, _⟩ := hd
  refine ⟨?_, ?_, ?_⟩
  · intro u v z t
    apply potential_add_cell is c first hf (fun x => triple first i a c π x v z)
    intro x l r k
    by_cases hl : l = c
    · by_cases hk : k = first
      · simp [triple, hk, hl, updateCol_ne hfi]
      · simp [triple, hk, updateCol_apply]
    · simp [triple, hl]
  · intro u v z t
    apply potential_add_cell is (π.symm c) i hi (fun x => triple first i a c π u x z)
    intro x l r k
    by_cases hl : π l = c
    · by_cases hk : k = i
      · simp [triple, hk, π.eq_symm_apply.mpr hl]
      · simp [triple, hk, updateCol_ne]
    · simp [triple, hl, mt π.eq_symm_apply.mp hl]
  · intro u v z t
    apply potential_add_cell is (π.symm a) i hi (fun x => triple first i a c π u v x)
    intro x l r k
    by_cases hl : π l = a
    · by_cases hk : k = i
      · simp [triple, hk, π.eq_symm_apply.mpr hl, hac]
      · simp [triple, hk, updateCol_ne]
    · simp [triple, hl, mt π.eq_symm_apply.mp hl]

omit [Fintype ι] [DecidableEq ι] in
/-- Extract the linear term using additivity and the same shear with one
or two slots already fixed. All calculations are over the integers. -/
private theorem shear_linear_part (T : (ι → ℤ) → (ι → ℤ) → (ι → ℤ) → ℤ)
    (U V : ι → ℤ) (H : (ι → ℤ) → (ι → ℤ))
    (h₁ : ∀ u v z t, T (u + t) v z = T u v z + T t v z)
    (h₂ : ∀ u v z t, T u (v + t) z = T u v z + T u t z)
    (h₃ : ∀ u v z t, T u v (z + t) = T u v z + T u v t)
    (hH : ∀ u v z, T (H u) (H v) (H z) = T u v z)
    (hU : H U = U + V) (hV : H V = V) :
    T V U U + T U V U + T U U V = 0 := by
  have h := hH U U U
  have ha := hH V U U
  have hb := hH U V U
  have hc := hH U U V
  have hd := hH U V V
  simp only [hU, hV, h₁, h₂, h₃] at h ha hb hc hd
  omega

private theorem shear_unit (a c x : ι) :
    transvection a c (1 : ℤ) *ᵥ unitVec x =
      if x = c then unitVec c + unitVec a else unitVec x := by
  unfold unitVec
  rw [mulVec_single_one]
  funext r
  change transvection a c (1 : ℤ) r x = _
  rw [← Matrix.mul_one (transvection a c (1 : ℤ))]
  by_cases hr : r = a
  · subst r
    rw [transvection_mul_apply_same]
    by_cases hx : x = c
    · simp [hx, one_apply, Pi.single_apply]
    · simp [hx, one_apply, Pi.single_apply, Ne.symm hx]
  · rw [transvection_mul_apply_of_ne _ _ _ _ hr]
    by_cases hx : x = c
    · simp [hx, hr, one_apply, Pi.single_apply]
    · simp [hx, one_apply, Pi.single_apply]

private theorem triple_shear (first i a c : ι) (π : Perm ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) (hac : a ≠ c) :
    let T := fun u v z => potential is (triple first i a c π u v z)
    T (unitVec a) (unitVec c) (unitVec c) + T (unitVec c) (unitVec a) (unitVec c) +
      T (unitVec c) (unitVec c) (unitVec a) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := triple_add first i a c π is hd hac
  let M := transvection a c (1 : ℤ)
  apply shear_linear_part (fun u v z => potential is (triple first i a c π u v z))
    (unitVec c) (unitVec a) (fun x => M *ᵥ x) h₁ h₂ h₃
  · intro u v z
    have ht : transformTable M (triple first i a c π u v z) =
        triple first i a c π (M *ᵥ u) (M *ᵥ v) (M *ᵥ z) := by
      funext j
      simp only [transformTable, triple, mul_updateCol, Matrix.mul_zero]
      have hfirst : M *ᵥ (if j = c then u else unitVec j) =
          if j = c then M *ᵥ u else unitVec j := by
        by_cases hj : j = c <;> simp [M, hj, shear_unit]
      have hsecond : M *ᵥ (if π j = c then v else if π j = a then z else unitVec (π j)) =
          if π j = c then M *ᵥ v else if π j = a then M *ᵥ z else unitVec (π j) := by
        by_cases hj : π j = c
        · simp [hj]
        · by_cases ha : π j = a
          · simp [ha, hac]
          · simp [M, hj, ha, shear_unit]
      rw [hfirst, hsecond]
    have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
    exact ht ▸ potential_transform M (det_transvection_of_ne a c hac _) is hi
      (triple first i a c π u v z)
  · simp [M, shear_unit]
  · simp [M, shear_unit, hac]

private def baseTable (first i : ι) (π : Perm ι) : Table ι ℤ :=
  place (place (0 : Table ι ℤ) first 1 1) i 1 π

omit [Fintype ι] in
private theorem baseTable_apply (first i : ι) (π : Perm ι) (j r k : ι) :
    baseTable first i π j r k = if k = i then unitVec (π j) r else
      if k = first then unitVec j r else 0 := by
  simp [baseTable, place, updateCol_apply, unitVec, Pi.single_apply, one_apply]

omit [Fintype ι] in
private theorem restore_table (first i a c : ι) (π : Perm ι) :
    triple first i a c π (unitVec c) (unitVec c) (unitVec a) = baseTable first i π := by
  funext j
  ext r k
  have hf : (if j = c then unitVec c else unitVec j) = unitVec j := by
    split <;> simp_all
  have hg : (if π j = c then unitVec c else if π j = a then unitVec a else unitVec (π j)) =
      unitVec (π j) := by
    by_cases hj : π j = c
    · simp [hj]
    · rw [if_neg hj]
      split
      · next h => rw [h]
      · rfl
  simp only [triple, hf, hg, baseTable_apply, updateCol_apply, Matrix.zero_apply]

omit [Fintype ι] in
private theorem split_table (first i a c : ι) (π : Perm ι) (hac : a ≠ c) :
    triple first i a c π (unitVec c) (unitVec a) (unitVec c) =
      baseTable first i (swap a c * π) := by
  funext j
  ext r k
  have hf : (if j = c then unitVec c else unitVec j) = unitVec j := by
    split <;> simp_all
  have hg : (if π j = c then unitVec a else if π j = a then unitVec c else unitVec (π j)) =
      unitVec ((swap a c * π) j) := by
    by_cases hj : π j = c
    · simp [hj]
    · by_cases ha : π j = a <;> simp [hj, ha, swap_apply_def, hac]
  simp only [triple, hf, hg, baseTable_apply, updateCol_apply, Matrix.zero_apply]

omit [Fintype ι] in
private theorem switch_table (first i a b c : ι) (π : Perm ι)
    (hfi : first ≠ i) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : π a = b) (hb : π b = c) :
    triple first i a c π (unitVec a) (unitVec c) (unitVec c) =
      fun j => if j = a ∨ j = b then
        Matrix.of (fun r k => baseTable first i π (swap a b j) (swap a c r) (swap first i k))
      else Matrix.of (fun r k => baseTable first i π (swap a b j) (swap a c r) k) := by
  funext j
  ext r k
  have ht (x : ι) : unitVec x (swap a c r) = unitVec (swap a c x) r := by
    have e : swap a c r = x ↔ r = swap a c x := by
      exact (swap a c).symm_apply_eq
    simp only [unitVec, Pi.single_apply, e]
  have hs : swap a c b = b := swap_apply_of_ne_of_ne hab.symm hbc
  by_cases hj : j = a
  · subst j
    by_cases hk : k = first
    · simp [triple, baseTable_apply, hk, updateCol_ne hfi, ht, hac, hb]
    by_cases hk' : k = i
    · simp [triple, baseTable_apply, hk', hfi, ht, hs, ha, hbc, hab.symm]
    · simp [triple, baseTable_apply, hk, hk', swap_apply_of_ne_of_ne hk hk',
        updateCol_ne]
  by_cases hj' : j = b
  · subst j
    by_cases hk : k = first
    · simp [triple, baseTable_apply, hk, updateCol_ne hfi, ht, hs, ha, hbc]
    by_cases hk' : k = i
    · simp [triple, baseTable_apply, hk', hfi, ht, hb]
    · simp [triple, baseTable_apply, hk, hk', swap_apply_of_ne_of_ne hk hk',
        updateCol_ne]
  have hpc : π j ≠ c := by rw [← hb]; exact π.injective.ne hj'
  have hf : (if j = c then unitVec a else unitVec j) = unitVec (swap a c j) := by
    by_cases hc : j = c <;> simp [hc, hj, swap_apply_def]
  have hg : (if π j = c then unitVec c else if π j = a then unitVec c else unitVec (π j)) =
      unitVec (swap a c (π j)) := by
    by_cases hj : π j = a <;> simp [hpc, hj, swap_apply_def, hac]
  simp only [triple, baseTable_apply, updateCol_apply, hf, hg, hj, hj', false_or,
    if_false, Matrix.of_apply, swap_apply_of_ne_of_ne hj hj', ht, Matrix.zero_apply]

private theorem switch_value (first i a b c : ι) (π : Perm ι)
    (is : List ι) (hd : (first :: i :: is).Nodup) (he : Even is.length)
    (hn : Even (Fintype.card ι)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : π a = b) (hb : π b = c) :
    potential is (triple first i a c π (unitVec a) (unitVec c) (unitVec c)) =
      potential is (baseTable first i π) := by
  have hfi : first ≠ i := fun e => (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (.inl e))
  have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
  let A := baseTable first i π ∘ (swap a b)
  let B : Table ι ℤ := fun j => Matrix.of (fun r k => A j (swap a c r) k)
  rw [switch_table first i a b c π hfi hab hac hbc ha hb]
  exact (potential_switch first i is hd B a b hab).trans
    ((potential_swap a c is hi he hn A).trans (potential_reindex (swap a b) is he _))

private theorem short_base_zero (first i : ι) (is : List ι)
    (hlen : is.length + 2 < Fintype.card ι) (π : Perm ι) :
    potential is (baseTable first i π) = 0 := by
  apply potential_eq_zero_of_missing is _ i {i, π.symm i}
  · intro j hj k
    simp only [mem_insert, mem_singleton, not_or] at hj
    have hij := Ne.symm hj.1
    have hp : i ≠ π j := Ne.symm (mt π.eq_symm_apply.mpr hj.2)
    simp [baseTable_apply, unitVec, hij, hp]
  · have h := Finset.card_insert_le i ({π.symm i} : Finset ι)
    rw [card_singleton] at h
    omega

/-- If the second row has a path a ↦ b ↦ c with distinct vertices, then
splitting off (a b) doubles its integer completion weight. -/
theorem weight_split (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (he : Even is.length) :
    ∀ a b : ι, a ≠ b → ∀ π : Perm ι, π a = b → π b ≠ a →
      2 * w (place (0 : Table ι ℤ) first 1 1) i is π =
        w (place (0 : Table ι ℤ) first 1 1) i is (swap a (π b) * π) := by
  intro a b hab π ha hba
  let c := π b
  have hac : a ≠ c := Ne.symm hba
  have hbc : b ≠ c := fun h => hab (π.injective (ha.trans h))
  unfold w
  simp only [Int.cast_id, Perm.sign_mul, Perm.sign_swap (Ne.symm hba), Units.val_neg, neg_one_mul]
  change 2 * ((Perm.sign π : ℤ) * potential is (baseTable first i π)) =
    -(Perm.sign π : ℤ) * potential is (baseTable first i (swap a c * π))
  by_cases hn : is.length + 2 = Fintype.card ι
  · have he' : Even (Fintype.card ι) := hn ▸ he.add even_two
    have h := triple_shear first i a c π is hd hac
    dsimp only at h
    rw [restore_table, split_table _ _ _ _ _ hac,
      switch_value first i a b c π is hd he he' hab hac hbc ha rfl] at h
    have hz : potential is (baseTable first i (swap a c * π)) =
        -(2 * potential is (baseTable first i π)) := by omega
    rw [hz]
    ring
  · have hle := hd.length_le_card
    simp only [List.length_cons] at hle
    have hlt : is.length + 2 < Fintype.card ι := by omega
    simp [short_base_zero first i is hlt]

end
end RotaPairs

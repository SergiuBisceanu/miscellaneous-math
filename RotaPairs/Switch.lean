import RotaPairs.Expand

/-!
Switching the two designated rows in one output column reverses every
completion sign. A repeated vector in a column kills every completion.
-/

namespace RotaPairs

open Equiv Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Swap the two entries of rows `first` and `i` in the output columns in `S`. -/
def switchTable (first i : ι) (S : Finset ι) (A : Table ι K) : Table ι K :=
  fun j => if j ∈ S then (A j).submatrix id (swap first i) else A j

omit [Fintype ι] [CommRing K] in
private theorem place_switchTable {first i k : ι} (hf : first ≠ k) (hi : i ≠ k)
    (S : Finset ι) (A : Table ι K) (B : Matrix ι ι K) (σ : Perm ι) :
    place (switchTable first i S A) k B σ =
      switchTable first i S (place A k B σ) := by
  funext j
  by_cases hj : j ∈ S
  · ext r x
    have hk : swap first i k = k := swap_apply_of_ne_of_ne hf.symm hi.symm
    have he : swap first i x = k ↔ x = k := by
      conv_lhs => rhs; rw [← hk]
      exact (swap first i).injective.eq_iff
    simp [place, switchTable, hj, Matrix.updateCol_apply, he]
  · simp [place, switchTable, hj]

/-- Each switched output column contributes one minus sign. -/
theorem potential_switch_set (first i : ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) (S : Finset ι) (A : Table ι K) :
    potential is (switchTable first i S A) = (-1 : K) ^ S.card * potential is A := by
  induction is generalizing A with
  | nil =>
    have hfi : first ≠ i := by simpa using hd
    rw [potential_nil, score, score]
    calc
      _ = ∏ j, ((if j ∈ S then (-1 : K) else 1) * (A j).det) := by
        apply prod_congr rfl
        intro j _
        by_cases hj : j ∈ S
        · simp [switchTable, hj, Matrix.det_permute', Perm.sign_swap hfi]
        · simp [switchTable, hj]
      _ = _ := by
        rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  | cons k ks ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have hd' : (first :: i :: ks).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hd.1.1, hd.1.2.2⟩, hd.2.1.2, hd.2.2.2⟩
    rw [potential_cons, signedStep, signedStep, Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [place_switchTable hd.1.2.1 hd.2.1.1, ih hd', mul_left_comm]

/-- A single flip reverses the sign. -/
theorem potential_switch_one (first i : ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) (A : Table ι K) (a : ι) :
    potential is (switchTable first i {a} A) = -potential is A := by
  rw [potential_switch_set first i is hd, card_singleton, pow_one, neg_one_mul]

/-- An even number of flips preserves the potential. -/
theorem potential_switch_even (first i : ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) (S : Finset ι) (he : Even S.card)
    (A : Table ι K) : potential is (switchTable first i S A) = potential is A := by
  rw [potential_switch_set first i is hd, he.neg_one_pow, one_mul]

/-- The two-column version with both output indices explicit. -/
theorem potential_switch (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (A : Table ι K) (a b : ι) (hab : a ≠ b) :
    potential is (fun j => if j = a ∨ j = b then
      Matrix.of (fun r k => A j r (swap first i k)) else A j) = potential is A := by
  have he : Even ({a,b} : Finset ι).card := by rw [card_pair hab]; exact even_two
  have h := potential_switch_even first i is hd {a,b} he A
  unfold switchTable at h
  simp only [mem_insert, mem_singleton] at h
  exact h

/-- Two equal vectors in one output column force each completion to vanish. -/
theorem potential_duplicate (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (A : Table ι K) (a : ι) (h : ∀ r, A a r first = A a r i) : potential is A = 0 := by
  induction is generalizing A with
  | nil =>
    have hfi : first ≠ i := by simpa using hd
    rw [potential_nil, score]
    exact prod_eq_zero (mem_univ a) (Matrix.det_zero_of_column_eq hfi h)
  | cons k ks ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have hd' : (first :: i :: ks).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hd.1.1, hd.1.2.2⟩, hd.2.1.2, hd.2.2.2⟩
    rw [potential_cons, signedStep]
    apply sum_eq_zero
    intro σ _
    apply mul_eq_zero_of_right
    apply ih hd'
    intro r
    rw [place_elsewhere _ hd.1.2.1, place_elsewhere _ hd.2.1.1, h]

/-- A fixed point of the second permutation repeats a coordinate vector. -/
theorem w_fixed (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (a : ι) (π : Perm ι) (ha : π a = a) :
    w (place (0 : Table ι ℤ) first 1 1) i is π = 0 := by
  have hfi : first ≠ i := fun e => (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (.inl e))
  unfold w
  apply mul_eq_zero_of_right
  apply potential_duplicate first i is hd _ a
  intro r
  rw [place_elsewhere _ hfi, place_here, place_here, ha, Perm.one_apply]

end
end RotaPairs

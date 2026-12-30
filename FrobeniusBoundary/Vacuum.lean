import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Saturation of the vacuum row

A tensor word has finitely many constituents, although the weight set need
not be finite. If their highest coefficients already account for the entire
rank of the word, none of its summands can have an extra coefficient.
-/

namespace FrobeniusBoundary.Vacuum

variable {ι : Type*} {s : Finset ι} {m : ι → ℕ}

/-- A sharp weighted lower bound is sharp for each positive summand. -/
theorem saturation {a b : ι → ℕ} (lower : ∀ i ∈ s, b i ≤ a i)
    (bound : ∑ i ∈ s, m i * a i ≤ ∑ i ∈ s, m i * b i)
    {i : ι} (hi : i ∈ s) (hm : 0 < m i) : a i = b i := by
  have le : ∀ j ∈ s, m j * b j ≤ m j * a j :=
    fun j hj => Nat.mul_le_mul_left _ (lower j hj)
  have he := le_antisymm (Finset.sum_le_sum le) bound
  exact Nat.eq_of_mul_eq_mul_left hm ((Finset.sum_eq_sum_iff_of_le le).mp he i hi).symm

section Ranks

variable [DecidableEq ι]

/-- Diagonal lower bounds force the Kronecker formula on each constituent. -/
theorem kronecker (r : ι → ι → ℕ)
    (support : ∀ i, i ∉ s → m i = 0)
    (top : ∀ i ∈ s, 1 ≤ r i i)
    (word : ∀ j, ∑ i ∈ s, m i * r i j = m j)
    {i : ι} (hm : 0 < m i) (j : ι) : r i j = if i = j then 1 else 0 := by
  have hi : i ∈ s := by_contra fun h => hm.ne' (support i h)
  refine saturation (a := fun k => r k j) (b := fun k => if k = j then 1 else 0)
    ?_ ?_ hi hm
  · intro k hk
    by_cases h : k = j
    · subst k
      simpa only [if_pos rfl] using top j hk
    · simp [h]
  · rw [word]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split
    · exact le_rfl
    · next hj => exact le_of_eq (support j hj)

/-- Degreewise version. Only a lower bound at the top degree of the
diagonal orbit is used, with no concentration assumed for the summands. -/
theorem graded (r : ι → ι → ℤ → ℕ) (d : ι → ℤ)
    (support : ∀ i, i ∉ s → m i = 0)
    (top : ∀ i ∈ s, 1 ≤ r i i (d i))
    (word : ∀ j k, ∑ i ∈ s, m i * r i j k = if k = d j then m j else 0)
    {i : ι} (hm : 0 < m i) (j : ι) (k : ℤ) :
    r i j k = if i = j ∧ k = d j then 1 else 0 := by
  by_cases hk : k = d j
  · subst k
    simp only [and_true]
    exact kronecker (fun a b => r a b (d b)) support top
      (fun b => by simpa using word b (d b)) hm j
  · have hi : i ∈ s := by_contra fun h => hm.ne' (support i h)
    simp only [hk, and_false, if_false]
    refine saturation (a := fun t => r t j k) (b := fun _ => 0)
      (fun _ _ => Nat.zero_le _) ?_ hi hm
    simp [word, hk]

end Ranks

/-- Composition of two graded rank matrices whose degree shifts are
differences of endpoint degrees. Only the contributing intermediate
weights need be included in the finite sum. -/
theorem compose (s : Finset ι) (d : ι → ℤ)
    (r q : ι → ι → ℤ → ℕ) (a b : ι → ι → ℕ)
    (hr : ∀ i j k, r i j k = if k = d j - d i then a i j else 0)
    (hq : ∀ i j k, q i j k = if k = d j - d i then b i j else 0)
    (i j : ι) (k : ℤ) :
    (∑ t ∈ s, ∑ᶠ l, r i t l * q t j (k - l)) =
      if k = d j - d i then ∑ t ∈ s, a i t * b t j else 0 := by
  have single (t : ι) : (∑ᶠ l, r i t l * q t j (k - l)) =
      if k = d j - d i then a i t * b t j else 0 := by
    rw [finsum_eq_single _ (d t - d i)]
    · have h : k - (d t - d i) = d j - d t ↔ k = d j - d i := by omega
      simp only [hr, hq, ite_true, h, mul_ite, mul_zero]
    · intro l hl
      simp [hr, hl]
  rw [Finset.sum_congr rfl fun t _ => single t]
  by_cases h : k = d j - d i <;> simp [h]

end FrobeniusBoundary.Vacuum

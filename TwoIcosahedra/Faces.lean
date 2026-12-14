import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The ten axes through opposite faces correspond to the pairs i < j of
coverings. Each sum uses a single representative of each face axis.
-/

namespace TwoIcosahedra.Faces

/-- Sum over unordered pairs by taking half the sum over ordered pairs. -/
theorem difference_sum {n : ℕ} (c : Fin n → ℂ) (hc : ∑ i, c i = 0) :
    (∑ i, ∑ j with i < j, (c i - c j) ^ 2) = n * ∑ i, c i ^ 2 := by
  let d (i j : Fin n) := if i < j then (c i - c j) ^ 2 else 0
  have pair (i j : Fin n) : d i j + d j i = (c i - c j) ^ 2 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [d, h, not_lt.mpr h.le]
    · simp [d]
    · simp [d, h, not_lt.mpr h.le, sub_sq_comm (c i)]
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    _ = ∑ i, ∑ j, (d i j + d j i) := by
      simp only [two_mul, Finset.sum_add_distrib, Finset.sum_filter, d]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      simp only [pair, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hc, mul_zero, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

variable {c : Fin 5 → ℂ} {F R : Fin 5 → Fin 5 → ℂ}
  (hc : ∑ i, c i = 0)
  (hF : ∀ i j, i < j → 27 * F i j ^ 2 = (c i - c j) ^ 2)

include hc hF

/-- F i j is the harmonic cubic evaluated on the unit face axis ij. -/
theorem face_formula :
    -(5 / 3) * ∑ i, c i ^ 2 = -9 * ∑ i, ∑ j with i < j, F i j ^ 2 := by
  have h : 27 * (∑ i, ∑ j with i < j, F i j ^ 2) = 5 * ∑ i, c i ^ 2 := by
    have hs : (∑ i, ∑ j with i < j, (c i - c j) ^ 2) = 5 * ∑ i, c i ^ 2 :=
      by simpa using difference_sum c hc
    rw [← hs]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      hF i j (Finset.mem_filter.mp hj).2
  linear_combination h / 3

/-- Substitute the evaluation identity for the ten contours. -/
theorem face_contours (hR : ∀ i j, i < j → 4 * R i j = 5 * F i j) :
    -(5 / 3) * ∑ i, c i ^ 2 = -(144 / 25) * ∑ i, ∑ j with i < j, R i j ^ 2 := by
  rw [face_formula hc hF]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have h := hR i j (Finset.mem_filter.mp hj).2
  linear_combination (9 / 25 * (4 * R i j + 5 * F i j)) * h

end TwoIcosahedra.Faces

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The local calculation at a repeated root. We use a null frame (a, a', b)
with a · a' = b · b = 1 and all other pairings zero. The tangent line
to the conic at [a] consists of the points [x a + y b].
-/

namespace TwoIcosahedra.Boundary

noncomputable section

abbrev Tensor := Fin 3 → Fin 3 → Fin 3 → ℂ

/-- Raising an index interchanges a and a' and fixes b. -/
def dual : Fin 3 → Fin 3 := ![1, 0, 2]

def contraction (T : Tensor) : ℂ :=
  ∑ i, ∑ j, ∑ k, T i j k * T (dual i) (dual j) (dual k)

def cubic (T : Tensor) (v : Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, T i j k * v i * v j * v k

/-- The last two conditions express vanishing of the cubic and its
tangential derivative at a. -/
structure AtRepeatedRoot (T : Tensor) : Prop where
  swap₁₂ : ∀ i j k, T i j k = T j i k
  swap₂₃ : ∀ i j k, T i j k = T i k j
  trace : ∀ j, 2 * T 0 1 j + T 2 2 j = 0
  value : T 0 0 0 = 0
  tangent : T 0 0 2 = 0

variable {T : Tensor} (h : AtRepeatedRoot T)

include h

theorem contraction_formula :
    contraction T = 30 * T 0 0 1 * T 0 1 1 + (5 / 2) * T 2 2 2 ^ 2 := by
  have h₀ := h.trace 0
  have h₁ := h.trace 1
  have h₂ := h.trace 2
  simp only [h.swap₁₂, h.swap₂₃] at h₀ h₁
  simp [contraction, dual, Fin.sum_univ_three, h.swap₁₂, h.swap₂₃, h.value, h.tangent]
  have e₀ : T 0 2 2 = -2 * T 0 0 1 := by linear_combination h₀
  have e₁ : T 1 2 2 = -2 * T 0 1 1 := by linear_combination h₁
  have e₂ : T 0 1 2 = -T 2 2 2 / 2 := by linear_combination h₂ / 2
  rw [e₀, e₁, e₂]
  ring

theorem tangent_restriction (x y : ℂ) :
    cubic T ![x, 0, y] = y ^ 2 * (-6 * x * T 0 0 1 + y * T 2 2 2) := by
  have h₀ := h.trace 0
  simp only [h.swap₁₂, h.swap₂₃] at h₀
  simp [cubic, Fin.sum_univ_three, h.swap₁₂, h.swap₂₃, h.value, h.tangent]
  linear_combination 3 * x * y ^ 2 * h₀

theorem null_iff_of_zero (h₀ : T 0 0 1 = 0) :
    contraction T = 0 ↔ T 2 2 2 = 0 := by
  rw [contraction_formula h, h₀]
  norm_num [mul_eq_zero]

theorem null_iff_of_nonzero (h₀ : T 0 0 1 ≠ 0) (h₂ : T 2 2 2 = 0) :
    contraction T = 0 ↔ T 0 1 1 = 0 := by
  rw [contraction_formula h, h₂]
  norm_num [mul_eq_zero, h₀]

/-- On the opposite tangent, the first-order term detects nullity when
the third intersection of the first tangent with the cubic is b. -/
theorem opposite_tangent (t : ℂ) :
    cubic T ![0, t, 1] = T 2 2 2 - 6 * T 0 1 1 * t +
      t ^ 2 * (3 * T 1 1 2 + t * T 1 1 1) := by
  have h₁ := h.trace 1
  simp only [h.swap₁₂, h.swap₂₃] at h₁
  simp [cubic, Fin.sum_univ_three, h.swap₁₂, h.swap₂₃]
  linear_combination 3 * t * h₁

/-- At a singular point, the entire tangent to the conic must lie on F. -/
theorem null_iff_line (h₀ : T 0 0 1 = 0) :
    contraction T = 0 ↔ ∀ x y : ℂ, cubic T ![x, 0, y] = 0 := by
  rw [null_iff_of_zero h h₀]
  constructor
  · intro h₂ x y
    simp [tangent_restriction h, h₀, h₂]
  · intro hm
    simpa [tangent_restriction h] using hm 0 1

/-- Second-order contact includes the case where the line is a component. -/
theorem null_iff_double_contact (h₀ : T 0 0 1 ≠ 0) (h₂ : T 2 2 2 = 0) :
    contraction T = 0 ↔ ∃ c d : ℂ, ∀ t : ℂ,
      cubic T ![0, t, 1] = t ^ 2 * (c + t * d) := by
  rw [null_iff_of_nonzero h h₀ h₂]
  constructor
  · intro hn
    exact ⟨3 * T 1 1 2, T 1 1 1, fun t => by simp [opposite_tangent h, hn, h₂]⟩
  · rintro ⟨c, d, he⟩
    have hu := he 1
    have hv := he (-1)
    have hw := he 2
    rw [opposite_tangent h, h₂] at hu hv hw
    linear_combination -1 / 6 * hu + 1 / 18 * hv + 1 / 36 * hw

/-- The order on the conic distinguishes a double root from a singularity
of the cubic. The last three terms also cover a root at infinity. -/
theorem conic_restriction (t : ℂ) :
    cubic T ![1, -(t ^ 2) / 2, t] =
      -(15 / 2) * T 0 0 1 * t ^ 2 + (5 / 2) * T 2 2 2 * t ^ 3 +
      (15 / 4) * T 0 1 1 * t ^ 4 + (3 / 4) * T 1 1 2 * t ^ 5 -
      (1 / 8) * T 1 1 1 * t ^ 6 := by
  have h₀ := h.trace 0
  have h₁ := h.trace 1
  have h₂ := h.trace 2
  simp only [h.swap₁₂, h.swap₂₃] at h₀ h₁
  simp [cubic, Fin.sum_univ_three, h.swap₁₂, h.swap₂₃, h.value, h.tangent]
  linear_combination 3 * t ^ 2 * h₀ - (3 / 2) * t ^ 4 * h₁ - (3 / 2) * t ^ 3 * h₂

end

end TwoIcosahedra.Boundary

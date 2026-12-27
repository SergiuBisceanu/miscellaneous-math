import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Directions in a disk

Viewed from the boundary, all other points lie in a common open half-plane.
Viewed from any point of the disk, distinct tips have distinct directions.
-/

open Complex
open scoped ComplexConjugate

namespace MoorePods

private lemma projection (x y z : ℂ) :
    dist y z ^ 2 = normSq (y - x) + dist z x ^ 2 - 2 * ((y - x) * conj (z - x)).re := by
  rw [dist_eq, dist_eq, Complex.sq_norm, Complex.sq_norm,
    ← sub_sub_sub_cancel_right y z x, normSq_sub]

private lemma real_ratio {a b x : ℂ} (hbx : b ≠ x)
    (hi : ((a - x) / (b - x)).im = 0) :
    a - x = (((a - x) / (b - x)).re : ℂ) * (b - x) := by
  have eq : (((a - x) / (b - x)).re : ℂ) = (a - x) / (b - x) := Complex.ext rfl hi.symm
  rw [eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hbx)]

/-- On the boundary no two displacements can point in opposite directions. -/
theorem slit_of_boundary {a b x z : ℂ} {r : ℝ} (ha : dist a z ≤ r)
    (hb : dist b z ≤ r) (hx : dist x z = r) (hax : a ≠ x) (hbx : b ≠ x) :
    (a - x) / (b - x) ∈ Complex.slitPlane := by
  have pos (y : ℂ) (hy : dist y z ≤ r) (hne : y ≠ x) :
      0 < ((y - x) * conj (z - x)).re := by
    have h := pow_le_pow_left₀ dist_nonneg hy 2
    rw [projection x y z, dist_comm z x, hx] at h
    linarith [normSq_pos.mpr (sub_ne_zero.mpr hne)]
  apply mem_slitPlane_iff.mpr
  by_cases hi : ((a - x) / (b - x)).im = 0
  · have h := pos a ha hax
    rw [real_ratio hbx hi, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    exact Or.inl (pos_of_mul_pos_left h (pos b hb hbx).le)
  · exact Or.inr hi

/-- Two distinct boundary points cannot be on the same ray from a disk point. -/
theorem arg_ne_zero {a b x z : ℂ} {r : ℝ} (ha : dist a z = r)
    (hb : dist b z = r) (hx : dist x z ≤ r) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    Complex.arg ((a - x) / (b - x)) ≠ 0 := by
  intro h
  obtain ⟨hk, hi⟩ := Complex.arg_eq_zero_iff.mp h
  let k := ((a - x) / (b - x)).re
  have eq : a - x = (k : ℂ) * (b - x) := real_ratio hbx hi
  have kp : 0 < k := hk.lt_of_ne (by
    intro he
    change 0 = k at he
    rw [← he, ofReal_zero, zero_mul] at eq
    exact hax (sub_eq_zero.mp eq))
  have A := projection x a z
  have B := projection x b z
  rw [ha, eq, normSq_mul, normSq_ofReal, mul_assoc (k : ℂ), mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero] at A
  rw [hb] at B
  have product : (k - 1) * (k * normSq (b - x) + (r ^ 2 - dist z x ^ 2)) = 0 := by
    linear_combination k * B - A
  have bound : dist z x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (by rwa [dist_comm]) 2
  have pos := add_pos_of_pos_of_nonneg
    (mul_pos kp (normSq_pos.mpr (sub_ne_zero.mpr hbx))) (sub_nonneg.mpr bound)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right pos.ne')
  rw [he, ofReal_one, one_mul] at eq
  exact hab (sub_left_injective eq)

end MoorePods

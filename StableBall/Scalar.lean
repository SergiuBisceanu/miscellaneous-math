import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supporting inequality for the polar integrand in real dimension four. -/
namespace StableBall

lemma fifth_root_minorant (x : ℝ) (hx : 0.964 ≤ x) :
    5 + (x^5 - 1) - 0.45 * (x^5 - 1)^2 ≤ 5*x := by
  let P (z : ℝ) := 0.45 * (z^4 + z^3 + z^2 + z + 1)^2 - (z^3 + 2*z^2 + 3*z + 4)
  have hp : 0 ≤ P x := by
    obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hx
    dsimp [P]
    ring_nf
    positivity
  rw [← sub_nonneg]
  convert mul_nonneg (sq_nonneg (x-1)) hp using 1
  dsimp [P]
  ring

theorem support (r t : ℝ) (hr : -(1/6) ≤ r) (ht : 0 < t) :
    5 + r - 0.45*r^2 ≤ (1+r)/t^4 + 4*t := by
  let x := (1+r) ^ ((5:ℝ)⁻¹)
  have h : 0 ≤ 1+r := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg h _
  have hx5 : x^5 = 1+r := Real.rpow_inv_natCast_pow h (by decide : (5:ℕ) ≠ 0)
  have hl : 0.964 ≤ x := by
    by_contra! h'
    have h5 := pow_le_pow_left₀ hx h'.le 5
    linarith only [h5, hx5, hr]
  have h1 := fifth_root_minorant x hl
  rw [hx5, add_sub_cancel_left] at h1
  refine h1.trans ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < t^4), ← hx5, ← sub_nonneg]
  have h2 : 0 ≤ x^3+2*x^2*t+3*x*t^2+4*t^3 := by positivity
  convert mul_nonneg (sq_nonneg (x-t)) h2 using 1
  ring

end StableBall

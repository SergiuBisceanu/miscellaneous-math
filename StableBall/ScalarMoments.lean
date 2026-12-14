import StableBall.Spectral

namespace StableBall.Spectral
open Real

private theorem root : (1.4142135:ℝ) ≤ √2 ∧ √2 ≤ (1.4142136:ℝ) := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact Real.sqrt_le_iff.mpr (by norm_num)

theorem h₂_bounds : |√2 * mean N₀ Q₀ + 80812/10000000| ≤ 2/1000000 := by
  obtain ⟨hl,hu⟩ := enclosure0
  obtain ⟨rl,ru⟩ := root
  have e := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2)
  have f := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 2)
  rw [abs_le]
  constructor <;> linarith

theorem w₂_bounds : |√2 * mean N₁ Q₁ + 239277/10000000| ≤ 2/1000000 := by
  obtain ⟨hl,hu⟩ := enclosure1
  obtain ⟨rl,ru⟩ := root
  have e := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2)
  have f := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg 2)
  rw [abs_le]
  constructor <;> linarith

theorem Dh_bounds : |mean N₂ Q₂ - 429287248/100000000000| ≤ 2/1000000 := by
  obtain ⟨hl,hu⟩ := enclosure2
  rw [abs_le]
  constructor <;> linarith

theorem Dw_bounds : |mean N₃ Q₃ - 17847999279/100000000000| ≤ 2/1000000 := by
  obtain ⟨hl,hu⟩ := enclosure3
  rw [abs_le]
  constructor <;> linarith

theorem mass_bounds : √2 * mean N₄ Q₄ ≤ 1456/1000 := by
  have e := mul_le_mul_of_nonneg_left enclosure4.2 (Real.sqrt_nonneg 2)
  linarith [root.2]

end StableBall.Spectral

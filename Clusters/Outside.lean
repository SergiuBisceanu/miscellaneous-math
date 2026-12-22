import Clusters.Construction

namespace Clusters.Hull

/-- A common nonzero scale makes the inverted points and the origin a
rational distance set exactly when the pole was at rational distance
from all seven original points. -/
theorem outside_pole (z : Fin 7 → ℂ) (hz : Function.Injective z)
    (hd : ∀ i j, RationalNorm (z i - z j)) (t : ℂ) (ht : ∀ i, z i ≠ t) :
    (∃ m : ℂ, m ≠ 0 ∧ (∀ i, RationalNorm (m / (z i - t))) ∧
      ∀ i j, RationalNorm (m / (z i - t) - m / (z j - t))) ↔
      ∀ i, RationalNorm (z i - t) := by
  have hn (i) := sub_ne_zero.mpr (ht i)
  have diff (m : ℂ) (i j) :
      m / (z i - t) - m / (z j - t) =
        (z j - z i) * (m / (z j - t)) / (z i - t) := by
    field_simp [hn]
    ring
  constructor
  · rintro ⟨m, hm, hw, hdist⟩ i
    obtain ⟨j, hji⟩ := exists_ne i
    have h := ((hd j i).mul (hw j)).div (hdist i j)
    have hnum := mul_ne_zero (sub_ne_zero.mpr (hz.ne hji)) (div_ne_zero hm (hn j))
    rw [diff, div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum] at h
    exact h
  · intro h
    have hw (i) := RationalNorm.div (show RationalNorm 1 from ⟨1, by simp⟩) (h i)
    refine ⟨1, one_ne_zero, hw, ?_⟩
    intro i j
    rw [diff]
    exact ((hd j i).mul (hw j)).div (h i)

end Clusters.Hull

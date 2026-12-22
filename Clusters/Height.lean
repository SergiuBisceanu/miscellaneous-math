import Clusters.Chart

namespace Clusters.Hull

/-- A strict upper bound for a finite nonempty family. -/
private theorem above_all {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ b : ℝ, ∀ i, f i < b := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i + 1, fun j => lt_of_le_of_lt (hi j (Finset.mem_univ _)) (lt_add_one _)⟩

/-- Choose a center to the right of all points, then above all intersections
of that vertical line with the nonvertical perpendicular bisectors. -/
private theorem choose_center {z : Fin 8 → ℂ} (hz : Distinct z) :
    ∃ γ : ℂ, (∀ i, z i ≠ γ) ∧
      ∀ i j, i ≠ 7 → j ≠ 7 → i ≠ j →
        Complex.normSq (z i - γ) ≠ Complex.normSq (z j - γ) := by
  obtain ⟨x, hx⟩ := above_all fun i => (z i).re
  let cut (ij : Fin 8 × Fin 8) :=
    (((z ij.1).re - x)^2 + (z ij.1).im^2 -
     ((z ij.2).re - x)^2 - (z ij.2).im^2) /
      (2 * ((z ij.1).im - (z ij.2).im))
  obtain ⟨y, hy⟩ := above_all cut
  refine ⟨⟨x, y⟩, ?_, ?_⟩
  · intro i he
    exact (hx i).ne (congrArg Complex.re he)
  · intro i j hi hj hij he
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at he
    by_cases h : (z i).im = (z j).im
    · have hsq : ((z i).re - x)^2 = ((z j).re - x)^2 := by
        rw [h] at he
        nlinarith
      apply hz i j hi hj hij
      refine Complex.ext ?_ h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h₁ | h₂
      · linarith
      · linarith [hx i, hx j]
    · apply (hy (i, j)).ne
      unfold cut
      apply (div_eq_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))).mpr
      linarith

private theorem height_identity (u v γ : ℂ) (hne : v ≠ u) :
    (2 * (u - γ) * (v - u)⁻¹ + 1).re * Complex.normSq (v - u) =
      Complex.normSq (v - γ) - Complex.normSq (u - γ) := by
  have hd := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)).ne'
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Order the finite marks by squared distance to a generic center. In
each chart with finite pole, the earlier marks lie in an open half-plane,
and all the later marks lie strictly on the other side. -/
theorem exists_height {z : Fin 8 → ℂ} (hz : Distinct z) :
    ∃ h : Fin 8 → ℝ, Function.Injective h ∧ (∀ i, i ≠ 7 → h i < h 7) ∧
      ∀ p, p ≠ 7 → ∃ α β : ℂ, α ≠ 0 ∧ ∀ i, i ≠ p →
        (α * view z p i + β).re ≠ 0 ∧
        ((α * view z p i + β).re < 0 ↔ h i < h p) := by
  obtain ⟨γ, hγ, hd⟩ := choose_center hz
  obtain ⟨b, hb⟩ := above_all fun i => Complex.normSq (z i - γ)
  let h (i : Fin 8) : ℝ := if i = 7 then b else Complex.normSq (z i - γ)
  have last : ∀ i, i ≠ 7 → h i < h 7 := by
    intro i hi
    simpa [h, hi] using hb i
  have hinj : Function.Injective h := by
    intro i j he
    by_cases hi : i = 7
    · subst i
      by_contra hj
      exact (last j (Ne.symm hj)).ne he.symm
    by_cases hj : j = 7
    · subst j
      exact ((last i hi).ne he).elim
    by_contra hij
    exact hd i j hi hj hij (by simpa [h, hi, hj] using he)
  refine ⟨h, hinj, last, ?_⟩
  intro p hp
  refine ⟨2 * (z p - γ), 1, mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hγ p)), ?_⟩
  intro i hip
  by_cases hi : i = 7
  · subst i
    simp [view, hp, (last p hp).not_gt]
  · have hn := hz i p hi hp hip
    have pos := Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)
    have he : (2 * (z p - γ) * view z p i + 1).re * Complex.normSq (z i - z p) =
        h i - h p := by
      simpa [view, h, hi, hp] using height_identity (z p) (z i) γ hn
    constructor
    · intro heq
      rw [heq, zero_mul] at he
      exact hip (hinj (sub_eq_zero.mp he.symm))
    · rw [← mul_lt_mul_iff_left₀ pos, zero_mul, he, sub_neg]

end Clusters.Hull

import MarkovTraces.Base

/-!
For the two shared states of the reversible family, the off-diagonal entries
of the direct block force a sharp lower bound on the private holding probability.
Above it there is a full open square of parameters with positive extensions.
-/

namespace MarkovTraces

private theorem direct_entries (h r s : ℝ) (hd : 0 < 1 - r*s) :
    72 * (1 - r*s) * direct (family h) r s 0 0 = 11 + 16*r + 16*s - 51*r*s ∧
    72 * (1 - r*s) * direct (family h) r s 0 1 = 32*r + 8*s - 11 - 21*r*s ∧
    72 * (1 - r*s) * direct (family h) r s 1 0 = 32*s + 8*r - 11 - 21*r*s ∧
    72 * (1 - r*s) * direct (family h) r s 1 1 = 11 + 16*r + 16*s - 51*r*s := by
  norm_num [direct, enterX, enterY, family]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem ordered_bound {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ 1 / 2)
    (hoff : 11 + 21 * r * s ≤ 32 * r + 8 * s) (hcap : r * s ≤ 1 / 9) :
    r = 1 / 3 ∧ s = 1 / 3 := by
  have hpos : 0 < 32 - 21 * s := by linarith
  have hmin : 1 / 3 ≤ s := by
    by_contra! h
    linarith only [hoff, mul_le_mul_of_nonneg_right hrs hpos.le,
      mul_pos (show 0 < 1 - 3 * s by linarith) (show 0 < 11 - 7 * s by linarith)]
  have heq : s = 1 / 3 := by
    by_contra h
    have hs' := lt_of_le_of_ne hmin (Ne.symm h)
    linarith only [mul_le_mul_of_nonneg_right hoff (show 0 ≤ s by linarith),
      mul_le_mul_of_nonneg_right hcap hpos.le,
      mul_pos (show 0 < 3 * s - 1 by linarith) (show 0 < 4 - 3 * s by linarith)]
  rw [heq] at hoff hrs
  exact ⟨by linarith, heq⟩

private theorem bound {r s : ℝ} (hr : r ≤ 1 / 2) (hs : s ≤ 1 / 2)
    (h₁ : 11 + 21 * r * s ≤ 32 * r + 8 * s)
    (h₂ : 11 + 21 * r * s ≤ 32 * s + 8 * r) (hcap : r * s ≤ 1 / 9) :
    r = 1 / 3 ∧ s = 1 / 3 := by
  rcases le_total r s with h | h
  · exact ordered_bound h hs h₁ hcap
  · exact (ordered_bound h hr (by linarith) (by linarith)).symm

private theorem off_pos {r s : ℝ} (hr : 1 / 3 < r) (hs : 1 / 3 < s) (hs' : s < 1 / 2) :
    11 + 21 * r * s < 32 * r + 8 * s := by
  linarith only [hs, mul_pos (sub_pos.mpr hr) (show 0 < 32 - 21 * s by linarith)]

private theorem box {h : ℝ} (hh : 1 / 9 < h) :
    ∃ b : ℝ, 1 / 3 < b ∧ b < 1 / 2 ∧ b * b < h := by
  let δ := min ((h - 1 / 9) / 2) (1 / 12)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have h₁ : δ ≤ (h - 1 / 9) / 2 := min_le_left _ _
  have h₂ : δ ≤ 1 / 12 := min_le_right _ _
  refine ⟨1 / 3 + δ, by linarith, by linarith, ?_⟩
  linarith [mul_pos hδ (show 0 < 1 / 3 - δ by linarith)]

/-- Feasibility forces the asserted threshold and pins down both parameters there. -/
theorem threshold_bound {h r s : ℝ} (hf : Feasible (family h) r s) :
    1 / 9 ≤ h ∧ (h = 1 / 9 → r = 1 / 3 ∧ s = 1 / 3) := by
  obtain ⟨hr, _, hs, _, cap, _, hx, hy, _, _, hD⟩ := hf
  change r * s ≤ h at cap
  have hr' : r ≤ 1 / 2 := by
    have := hx 1
    norm_num [family] at this
    linarith
  have hs' : s ≤ 1 / 2 := by
    have := hy 0
    norm_num [family] at this
    linarith
  have hd : 0 < 1 - r*s := by nlinarith
  obtain ⟨_, e, f, _⟩ := direct_entries h r s hd
  have hpos : 0 < 72 * (1 - r*s) := by positivity
  have hlow (hle : h ≤ 1 / 9) : r = 1 / 3 ∧ s = 1 / 3 :=
    bound hr' hs' (by linarith only [e, mul_nonneg hpos.le (hD 0 1)])
      (by linarith only [f, mul_nonneg hpos.le (hD 1 0)]) (cap.trans hle)
  refine ⟨?_, fun he => hlow he.le⟩
  by_contra! hlt
  obtain ⟨rfl, rfl⟩ := hlow hlt.le
  linarith

/-- The same point witnesses existence throughout the closed upper regime. -/
theorem threshold_witness {h : ℝ} (hh : 1 / 9 ≤ h) :
    Feasible (family h) (1 / 3) (1 / 3) := by
  norm_num [Feasible, family, direct, enterX, enterY, Fin.forall_fin_two]
  exact hh

private theorem direct_pos {h r s : ℝ} (hr : 1 / 3 < r) (hr' : r < 1 / 2)
    (hs : 1 / 3 < s) (hs' : s < 1 / 2) (hd : 0 < 1 - r*s) :
    ∀ i j, 0 < direct (family h) r s i j := by
  obtain ⟨e₀₀, e₀₁, e₁₀, e₁₁⟩ := direct_entries h r s hd
  have cap : r*s < 1 / 4 := by nlinarith
  have diag : 0 < 11 + 16*r + 16*s - 51*r*s := by linarith
  have hpos : 0 < 72 * (1 - r*s) := by positivity
  intro i j
  apply pos_of_mul_pos_right _ hpos.le
  fin_cases i <;> fin_cases j
  · exact e₀₀.symm ▸ diag
  · change 0 < 72 * (1 - r*s) * direct (family h) r s 0 1
    linarith only [e₀₁, off_pos hr hs hs']
  · change 0 < 72 * (1 - r*s) * direct (family h) r s 1 0
    linarith only [e₁₀, off_pos hs hr hr']
  · exact e₁₁.symm ▸ diag

/-- Above the threshold, the parameter set contains an open square whose
corresponding transition matrices are strictly positive. -/
theorem threshold_box {h : ℝ} (hh : 1 / 9 < h) (hh' : h < 1) :
    ∃ b : ℝ, 1 / 3 < b ∧ ∀ r s : ℝ, 1 / 3 < r → r < b → 1 / 3 < s → s < b →
      Feasible (family h) r s ∧ (candidate (family h) r s).Positive := by
  obtain ⟨b, hb, hb', hb₂⟩ := box hh
  refine ⟨b, hb, ?_⟩
  intro r s hr hrb hs hsb
  have hr' := hrb.trans hb'
  have hs' := hsb.trans hb'
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have cap : r*s < h := lt_trans (mul_lt_mul hrb hsb.le hs₀ (by linarith)) hb₂
  have hd : 0 < 1 - r*s := by linarith
  have hx (t : ℝ) (ht : t < 1 / 2) : ∀ i, t * (family h).v i < (family h).u i := by
    intro i
    fin_cases i <;> norm_num [family] <;> linarith only [ht]
  have hy (t : ℝ) (ht : t < 1 / 2) : ∀ i, t * (family h).u i < (family h).v i := by
    intro i
    fin_cases i <;> norm_num [family] <;> linarith only [ht]
  have hD := direct_pos (h := h) hr hr' hs hs' hd
  have w : 0 < (1 - h) / (1 - r*s) := div_pos (sub_pos.mpr hh') hd
  have lt : 0 < 1 - (1 - h) / (1 - r*s) := by
    exact sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  constructor
  · exact ⟨hr₀.le, by linarith, hs₀.le, by linarith, cap.le, cap.le,
      fun i => (hx r hr' i).le, fun i => (hy s hs' i).le, fun i => (hy r hr' i).le,
      fun i => (hx s hs' i).le, fun i j => (hD i j).le⟩
  · exact ⟨hD, fun i => div_pos (sub_pos.mpr (hx s hs' i)) hd,
      fun i => div_pos (sub_pos.mpr (hy r hr' i)) hd,
      fun i => mul_pos w (sub_pos.mpr (hx r hr' i)), fun i => mul_pos w (sub_pos.mpr (hy s hs' i)),
      lt, mul_pos w hr₀, mul_pos w hs₀, lt⟩

end MarkovTraces

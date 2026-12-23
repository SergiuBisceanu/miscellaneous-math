import MarkovTraces.Base

/-! The two switching probabilities determine the whole joint matrix.
The trace equations here are algebraic. Row sums are handled separately. -/

namespace MarkovTraces

variable {ι : Type} {d : Data ι} {M : Joint ι} {r s : ℝ}

/-- The two entrance columns solve a linear system with determinant 1 − rs. -/
private theorem entrance_equations (d : Data ι) (h : 0 < 1 - r*s) (i : ι) :
    enterX d r s i + enterY d r s i * s = d.c i ∧
    enterY d r s i + enterX d r s i * r = d.f i := by
  unfold enterX enterY
  constructor <;> rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h.ne'] <;> ring

private theorem candidate_nonneg_iff (ha : d.a < 1) (hb : d.b < 1)
    (h : 0 < 1 - r*s) (hr : r ≤ 1) (hs : s ≤ 1) :
    (candidate d r s).Nonneg ↔ Feasible d r s := by
  have hx := div_pos (sub_pos.mpr ha) h
  have hy := div_pos (sub_pos.mpr hb) h
  constructor
  · rintro ⟨hD, hp, hq, hu, hv, hxx, hxy, hyx, hyy⟩
    refine ⟨nonneg_of_mul_nonneg_right hxy hx, hr, nonneg_of_mul_nonneg_right hyx hy, hs,
      ?_, ?_, fun j => sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu j) hx),
      fun j => sub_nonneg.mp (nonneg_of_mul_nonneg_right (hv j) hy), ?_, ?_, hD⟩
    · have h₁ := (div_le_iff₀ h).mp (sub_nonneg.mp hxx)
      linarith
    · have h₁ := (div_le_iff₀ h).mp (sub_nonneg.mp hyy)
      linarith
    · intro i
      have h₁ := (le_div_iff₀ h).mp (hq i)
      linarith
    · intro i
      have h₁ := (le_div_iff₀ h).mp (hp i)
      linarith
  · rintro ⟨hr₀, _, hs₀, _, h₁, h₂, hu, hv, hq, hp, hD⟩
    exact ⟨hD, fun i => div_nonneg (sub_nonneg.mpr (hp i)) h.le,
      fun i => div_nonneg (sub_nonneg.mpr (hq i)) h.le,
      fun j => mul_nonneg hx.le (sub_nonneg.mpr (hu j)),
      fun j => mul_nonneg hy.le (sub_nonneg.mpr (hv j)),
      sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith)), mul_nonneg hx.le hr₀,
      mul_nonneg hy.le hs₀, sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith))⟩

/-- Switching probabilities can be read back from a feasible joint matrix. -/
theorem recover_candidate (ha : d.a < 1) (hb : d.b < 1) (h : Feasible d r s) :
    (candidate d r s).r = r ∧ (candidate d r s).s = s := by
  have hd := sub_pos.mpr (lt_of_le_of_lt h.2.2.2.2.1 ha)
  have hx := div_pos (sub_pos.mpr ha) hd
  have hy := div_pos (sub_pos.mpr hb) hd
  simp only [Joint.r, Joint.s, candidate, sub_sub_cancel]
  exact ⟨mul_div_cancel_left₀ _ hx.ne', mul_div_cancel_left₀ _ hy.ne'⟩

/-- Every feasible pair gives a nonnegative joint matrix with both prescribed traces. -/
theorem traces_candidate (ha : d.a < 1) (hb : d.b < 1) (h : Feasible d r s) :
    (candidate d r s).Nonneg ∧ Traces d (candidate d r s) := by
  have hd := sub_pos.mpr (lt_of_le_of_lt h.2.2.2.2.1 ha)
  have hx := div_pos (sub_pos.mpr ha) hd
  have hy := div_pos (sub_pos.mpr hb) hd
  obtain ⟨hr, hs⟩ := recover_candidate ha hb h
  refine ⟨(candidate_nonneg_iff ha hb hd h.2.1 h.2.2.2.1).mpr h, ?_⟩
  simp only [Traces, hr, hs]
  simp only [candidate, sub_sub_cancel, mul_div_cancel_left₀ _ hx.ne',
    mul_div_cancel_left₀ _ hy.ne']
  refine ⟨?_, fun i => (entrance_equations d hd i).1, ?_, ?_, ?_,
    fun i => (entrance_equations d hd i).2, ?_, ?_⟩
  · intro i j
    unfold direct
    linear_combination -d.u j * (entrance_equations d hd i).1
  · intro j
    field_simp
    ring
  · field_simp
    ring
  · intro i j
    unfold direct
    linear_combination -d.v j * (entrance_equations d hd i).2
  · intro j
    field_simp
    ring
  · field_simp
    ring

/-- After division by the probabilities of leaving the private self-loops,
the two exit equations have the same determinant as the entrance equations. -/
private theorem exits_unique {X Y u v : ℝ} (hd : 0 < 1 - r*s)
    (hu : X + r * Y = (1 - r*s) * u) (hv : Y + s * X = (1 - r*s) * v) :
    X = u - r * v ∧ Y = v - s * u := by
  constructor
  · apply mul_left_cancel₀ hd.ne'
    linear_combination hu - r * hv
  · apply mul_left_cancel₀ hd.ne'
    linear_combination hv - s * hu

/-- Elimination of the two private states determines all nine blocks. -/
theorem candidate_of_traces (ha : d.a < 1) (hb : d.b < 1) (hn : M.Nonneg)
    (ht : Traces d M) (hx : M.xx < 1) (hy : M.yy < 1) (hr : M.r ≤ 1) (hs : M.s ≤ 1) :
    Feasible d M.r M.s ∧ M = candidate d M.r M.s := by
  obtain ⟨hD, hc, hu, hxx, _, hf, hv, hyy⟩ := ht
  have hx' := (sub_pos.mpr hx).ne'
  have hy' := (sub_pos.mpr hy).ne'
  have hxy : (1 - M.xx) * M.r = M.xy := mul_div_cancel₀ _ hx'
  have hyx : (1 - M.yy) * M.s = M.yx := mul_div_cancel₀ _ hy'
  -- Loop equations first. Positivity of the determinant follows from either loop.
  have ha' : (1 - M.xx) * (1 - M.r*M.s) = 1 - d.a := by
    rw [← hxx, ← hxy]
    ring
  have hb' : (1 - M.yy) * (1 - M.r*M.s) = 1 - d.b := by
    rw [← hyy, ← hyx]
    ring
  have hd : 0 < 1 - M.r*M.s :=
    pos_of_mul_pos_right (ha'.symm ▸ sub_pos.mpr ha) (sub_pos.mpr hx).le
  have hα := (eq_div_iff hd.ne').mpr ha'
  have hβ := (eq_div_iff hd.ne').mpr hb'
  have hp (i : ι) : M.p i = enterX d M.r M.s i := by
    unfold enterX
    rw [eq_div_iff hd.ne', ← hc i, ← hf i]
    ring
  have hq (i : ι) : M.q i = enterY d M.r M.s i := by
    unfold enterY
    rw [eq_div_iff hd.ne', ← hc i, ← hf i]
    ring
  have hexit (j : ι) :
      M.xO j / (1 - M.xx) = d.u j - M.r * d.v j ∧
      M.yO j / (1 - M.yy) = d.v j - M.s * d.u j := by
    apply exits_unique hd
    · apply mul_left_cancel₀ hx'
      rw [mul_add, mul_div_cancel₀ _ hx', ← mul_assoc, hxy, ← mul_assoc, ha']
      exact hu j
    · apply mul_left_cancel₀ hy'
      rw [mul_add, mul_div_cancel₀ _ hy', ← mul_assoc, hyx, ← mul_assoc, hb']
      exact hv j
  have heq : M = candidate d M.r M.s := by
    apply Joint.ext
    · funext i j
      change M.D i j = direct d M.r M.s i j
      unfold direct
      rw [← hp i, ← hq i]
      have h := hD i j
      rw [(hexit j).2, ← hc i] at h
      linear_combination h
    · exact funext hp
    · exact funext hq
    · funext j
      simp only [candidate, ← hα, ← (hexit j).1, mul_div_cancel₀ _ hx']
    · funext j
      simp only [candidate, ← hβ, ← (hexit j).2, mul_div_cancel₀ _ hy']
    · simp only [candidate, ← hα, sub_sub_cancel]
    · exact (hα ▸ hxy).symm
    · exact (hβ ▸ hyx).symm
    · simp only [candidate, ← hβ, sub_sub_cancel]
  exact ⟨(candidate_nonneg_iff ha hb hd hr hs).mp (heq ▸ hn), heq⟩

end MarkovTraces

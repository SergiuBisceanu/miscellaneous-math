import Puthoff.Sharp

/-! Equality in the sharp Kepler comparison determines the half-width at each center. -/
open MeasureTheory Set Real
noncomputable section
namespace Puthoff.Compare

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b : Ω → ℝ} {ν : Measure ℝ} {m u k W : ℝ → ℝ}

/-- If the width differs from the prescribed one, choose a rational test width
between them, closer to the prescribed value. The two intervals then nest in
the wrong order for equality in the hinge bound. -/
theorem contact_width (D : Sweep.Data m u k W) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c)
    (tight : ∀ r : ℚ, 0 < (r : ℝ) →
      Hinge.orbit (m z) c (m r) r = max (m z - m r) 0) : c = z := by
  rcases lt_trichotomy c z with h|h|h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (c + z) / 2 < z by linarith)
    have hpos : 0 < (r : ℝ) := by linarith
    have hm : m r < m z := D.centers hpos.le hz hr'
    have hl : m z - z ≤ m r - r := D.left.antitoneOn hpos.le hz hr'.le
    have e := tight r hpos
    rw [Hinge.inner hc (by linarith) (by linarith),
      max_eq_left (sub_nonneg.mpr hm.le)] at e
    linarith
  · exact h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show z < (c + z) / 2 by linarith)
    have hpos : 0 < (r : ℝ) := hz.trans_lt hr
    have hm : m z < m r := D.centers hz hpos.le hr
    have hl : m r - r ≤ m z - z := D.left.antitoneOn hz hpos.le hr.le
    have e := tight r hpos
    rw [Hinge.outer hpos.le (by linarith) (by linarith),
      max_eq_right (sub_nonpos.mpr hm.le)] at e
    linarith

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma premium_shift (M : Centers μ a) (s t : ℝ) :
    premium μ a s - premium μ a t ≤ |s-t| := by
  unfold premium
  rw [← integral_sub (M.put_int s) (M.put_int t)]
  have h := integral_mono ((M.put_int s).sub (M.put_int t))
    (integrable_const (μ := μ) |s-t|) (by
      intro ω
      change max (s-a ω) 0 - max (t-a ω) 0 ≤ |s-t|
      apply (max_sub_max_le_max _ _ _ _).trans
      rw [sub_sub_sub_cancel_right, sub_self]
      exact max_le (le_abs_self _) (abs_nonneg _))
  simpa using h

theorem Centers.premium_continuous (M : Centers μ a) : Continuous (premium μ a) := by
  suffices LipschitzWith 1 (premium μ a) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨premium_shift M s t, by rw [abs_sub_comm]; exact premium_shift M t s⟩

/-- Positivity of the reciprocal-cost weight upgrades optimality to equality
of every put price, including the prices at the countably many test centers. -/
theorem premium_eq (D : Sweep.Data m u k W) (N : Mixture ν m id)
    (M : Mixture μ a b) (opt : moment μ a = moment ν m) :
    EqOn (premium ν m) (premium μ a) (Ioi 0) := by
  obtain ⟨i, e⟩ := N.centers.integrate
  obtain ⟨i', e'⟩ := M.centers.integrate
  have h : (fun s => 2 / s ^ 3 * premium ν m s) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => 2 / s ^ 3 * premium μ a s) := by
    refine (integral_eq_iff_of_ae_le i i' ?_).mp ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      exact mul_le_mul_of_nonneg_left (dominates D N M hs') (by positivity)
    · rw [e, e']
      unfold moment at opt
      linarith
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioi
    N.centers.premium_continuous.continuousOn M.centers.premium_continuous.continuousOn
  filter_upwards [h, ae_restrict_mem (μ := volume) measurableSet_Ioi] with s he hs
  have hs' : 0 < s := hs
  exact mul_left_cancel₀ (by positivity : 2 / s ^ 3 ≠ 0) he

private lemma ae_contact (D : Sweep.Data m u k W) (N : Mixture ν m id)
    (M : Mixture μ a b) (opt : moment μ a = moment ν m) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂μ, Hinge.orbit (a ω) (b ω) (m d) d = max (a ω - m d) 0 := by
  let s := m d
  have p : premium μ a s = observation s d - 2 + s :=
    (premium_eq D N M opt (show s ∈ Ioi 0 from hd.trans (D.regular d hd))).symm.trans
      (Mixture.tight D N hd.le)
  have parity (ω : Ω) : max (a ω - s) 0 = put (a ω) s + a ω - s := by
    unfold put
    simp only [max_def]
    split_ifs <;> linarith
  have j : Integrable (fun ω => put (a ω) s + a ω) μ :=
    (M.centers.put_int s).add M.centers.first
  have i : Integrable (fun ω => max (a ω - s) 0) μ := by
    simp_rw [parity]
    exact j.sub (integrable_const s)
  refine (integral_eq_iff_of_ae_le (M.finite s d hd.le) i ?_).mp ?_
  · filter_upwards [M.ellipse] with ω ho
    exact Hinge.bound ho.1 hd.le
  · simp_rw [parity]
    rw [M.radial s d hd.le, integral_sub j (integrable_const s),
      integral_add (M.centers.put_int s) M.centers.first, M.mean,
      ← premium, p, integral_const]
    simp
    ring

/-- Every optimizer lies almost surely on the prescribed curve of ellipses.
Only rational positive tests need to hold on the same full-measure set. -/
theorem rigidity (D : Sweep.Data m u k W) (N : Mixture ν m id)
    (M : Mixture μ a b) (opt : moment μ a = moment ν m) :
    ∀ᵐ ω ∂μ, a ω = m (b ω) := by
  have hz : 0 < m 0 := by
    have hl : m 1 - 1 < m 0 - 0 := D.left left_mem_Ici (show (0:ℝ) ≤ 1 from zero_le_one) zero_lt_one
    linarith [D.regular 1 zero_lt_one]
  have low : premium μ a (m 0) = 0 := by
    rw [← premium_eq D N M opt (show m 0 ∈ Ioi 0 from hz)]
    apply integral_eq_zero_of_ae
    filter_upwards [N.ellipse] with x hx
    have hx' : 0 ≤ x := hx.1
    exact max_eq_right (sub_nonpos.mpr (D.centers.monotoneOn left_mem_Ici hx' hx'))
  have floor := (integral_eq_zero_iff_of_nonneg
    (fun ω => le_max_right (m 0 - a ω) 0) (M.centers.put_int (m 0))).mp low
  have tests : ∀ᵐ ω ∂μ, ∀ r : ℚ, 0 < (r : ℝ) →
      Hinge.orbit (a ω) (b ω) (m r) r = max (a ω - m r) 0 := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 0 < (r : ℝ)
    · exact (ae_contact D N M opt hr).mono fun _ he _ => he
    · exact Filter.Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [M.ellipse, floor, tests] with ω hc h0 ht
  have ha := hc.1.trans_lt hc.2
  have lo : m 0 ≤ a ω := sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq h0))
  obtain ⟨z, h, he⟩ := intermediate_value_Icc ha.le (D.center.mono Icc_subset_Ici_self)
    (show a ω ∈ Icc (m 0) (m (a ω)) from ⟨lo, (D.regular _ ha).le⟩)
  rw [← he] at ht
  rw [contact_width D h.1 hc.1 ht, he]

end Puthoff.Compare

import Mathlib

/-! The exact minimum of the capacity bound after the flux comparison.
Angles use radians. The independent variable q is the mass length divided
by the charge length. The continuum estimate is an explicit hypothesis. -/

noncomputable section
namespace Puthoff.Envelope
open Real Set

def numerator (q x : ℝ) := 1 + sin x ^ 2 - 2 * q * sin x
def denominator (x : ℝ) := x * cos x
def bound (q x : ℝ) := numerator q x / denominator x

def slope (q x : ℝ) :=
  (2 * sin x * cos x - 2 * q * cos x) * denominator x -
    numerator q x * (cos x - x * sin x)

variable {a x y q : ℝ}

lemma cos_pos (h : x ∈ Ioo (0:ℝ) (π/2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

lemma den_pos (h : x ∈ Ioo (0:ℝ) (π/2)) : 0 < denominator x :=
  mul_pos h.1 (cos_pos h)

lemma num_pos (hq : q ∈ Ioo (0:ℝ) 1) (x : ℝ) : 0 < numerator q x := by
  unfold numerator
  nlinarith [sq_nonneg (sin x - q), hq.1, hq.2]

lemma dNum (q x : ℝ) :
    HasDerivAt (numerator q) (2 * sin x * cos x - 2 * q * cos x) x := by
  unfold numerator
  convert (((hasDerivAt_sin x).pow 2).const_add 1).sub
    ((hasDerivAt_sin x).const_mul (2 * q)) using 1
  simp

lemma dDen (x : ℝ) : HasDerivAt denominator (cos x - x * sin x) x := by
  unfold denominator
  convert (hasDerivAt_id' x).mul (hasDerivAt_cos x) using 1
  simp; ring

theorem bound_deriv (q : ℝ) (h : x ∈ Ioo (0:ℝ) (π/2)) :
    HasDerivAt (bound q) (slope q x / denominator x ^ 2) x :=
  (dNum q x).div (dDen x) (den_pos h).ne'

theorem slope_deriv (q x : ℝ) :
    HasDerivAt (slope q)
      (3 * x * cos x ^ 3 + 2 * sin x * numerator q x) x := by
  have hn : HasDerivAt (fun z => 2 * sin z * cos z - 2 * q * cos z)
      (2 * cos x ^ 2 - 2 * sin x ^ 2 + 2 * q * sin x) x := by
    convert (((hasDerivAt_sin x).const_mul 2).mul (hasDerivAt_cos x)).sub
      ((hasDerivAt_cos x).const_mul (2 * q)) using 1
    simp; ring
  have hd : HasDerivAt (fun z => cos z - z * sin z)
      (-2 * sin x - x * cos x) x := by
    convert (hasDerivAt_cos x).sub ((hasDerivAt_id' x).mul (hasDerivAt_sin x)) using 1
    simp; ring
  unfold slope
  convert (hn.mul (dDen x)).sub ((dNum q x).mul hd) using 1
  unfold denominator numerator
  linear_combination x * cos x * (Real.sin_sq_add_cos_sq x)

lemma slope_zero (q : ℝ) : slope q 0 = -1 := by
  simp [slope, numerator, denominator]

lemma endpoint (a : ℝ) :
    slope (sin a) a = cos a ^ 2 * (a * sin a - cos a) := by
  unfold slope numerator denominator
  rw [Real.cos_sq']
  ring

lemma bound_endpoint (h : a ∈ Ioo (0:ℝ) (π/2)) :
    bound (sin a) a = cos a / a := by
  have ha := h.1
  have hc := cos_pos h
  unfold bound numerator denominator
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq a]

lemma slope_strict (ha : a ∈ Ioo (0:ℝ) (π/2)) (hq : q ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (slope q) (Icc 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 a)
    (continuous_iff_continuousAt.mpr fun x => (slope_deriv q x).continuousAt).continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(slope_deriv q t).deriv]
  have ht0 := ht.1
  have ht1 := ht.2.trans ha.2
  have hc := cos_pos ⟨ht0, ht1⟩
  have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hn := num_pos hq t
  positivity

lemma sin_range (ha : a ∈ Ioo (0:ℝ) (π/2)) : sin a ∈ Ioo (0:ℝ) 1 := by
  refine ⟨sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, Real.pi_pos]), ?_⟩
  simpa using sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [ha.1, Real.pi_pos] : -(π / 2) ≤ a) le_rfl ha.2

lemma left (ha : a ∈ Ioo (0:ℝ) (π/2)) (hq : q ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) a) (hy : y ∈ Ioc (0:ℝ) a)
    (hxy : x < y) (hn : slope q y ≤ 0) : bound q y < bound q x := by
  have hb (t) (ht : t ∈ Icc x y) : t ∈ Ioo (0:ℝ) (π/2) :=
    ⟨hx.1.trans_le ht.1, (ht.2.trans hy.2).trans_lt ha.2⟩
  have anti : StrictAntiOn (bound q) (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun t ht => (bound_deriv q (hb t ht)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have H := hb t (Ioo_subset_Icc_self ht)
    rw [(bound_deriv q H).deriv]
    have lt := slope_strict ha hq ⟨H.1.le, ht.2.le.trans hy.2⟩
      ⟨hy.1.le, hy.2⟩ ht.2
    exact div_neg_of_neg_of_pos (lt.trans_le hn) (pow_pos (den_pos H) 2)
  exact anti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy


lemma right (ha : a ∈ Ioo (0:ℝ) (π/2)) (hq : q ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) a) (hy : y ∈ Ioc (0:ℝ) a)
    (hxy : x < y) (hn : 0 ≤ slope q x) : bound q x < bound q y := by
  have hb (t) (ht : t ∈ Icc x y) : t ∈ Ioo (0:ℝ) (π/2) :=
    ⟨hx.1.trans_le ht.1, (ht.2.trans hy.2).trans_lt ha.2⟩
  have mono : StrictMonoOn (bound q) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun t ht => (bound_deriv q (hb t ht)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have H := hb t (Ioo_subset_Icc_self ht)
    rw [(bound_deriv q H).deriv]
    have lt := slope_strict ha hq ⟨hx.1.le,hx.2⟩
      ⟨H.1.le, ht.2.le.trans hy.2⟩ ht.1
    exact div_pos (hn.trans_lt lt) (pow_pos (den_pos H) 2)
  exact mono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy


/-- At the threshold itself the unique minimum is still at the endpoint. -/
theorem sphere_minimum (ha : a ∈ Ioo (0:ℝ) (π/2)) (h : a * sin a ≤ cos a)
    (hx : x ∈ Ioo (0:ℝ) a) : cos a / a < bound (sin a) x := by
  rw [← bound_endpoint ha]
  exact left ha (sin_range ha) (Ioo_subset_Ioc_self hx)
    ⟨ha.1, le_rfl⟩ hx.2 (by
      rw [endpoint]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h))

/-- Above the transition there is one interior minimum, strictly lower than the sphere. -/
theorem interior_minimum (ha : a ∈ Ioo (0:ℝ) (π/2)) (h : cos a < a * sin a) :
    ∃ x ∈ Ioo (0:ℝ) a, slope (sin a) x = 0 ∧
      bound (sin a) x < cos a / a ∧
      ∀ y ∈ Ioc (0:ℝ) a, y ≠ x → bound (sin a) x < bound (sin a) y := by
  have hl : slope (sin a) 0 < 0 := by rw [slope_zero]; norm_num
  have hr : 0 < slope (sin a) a := by
    rw [endpoint]
    exact mul_pos (pow_pos (cos_pos ha) 2) (sub_pos.mpr h)
  have hc : Continuous (slope (sin a)) :=
    continuous_iff_continuousAt.mpr fun t => (slope_deriv (sin a) t).continuousAt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc ha.1.le hc.continuousOn ⟨hl.le, hr.le⟩
  have h0 : 0 < z := hz.1.lt_of_ne (by rintro rfl; exact hl.ne he)
  have h1 : z < a := hz.2.lt_of_ne (by rintro rfl; exact hr.ne he.symm)
  have H : z ∈ Ioc (0:ℝ) a := ⟨h0, h1.le⟩
  refine ⟨z, ⟨h0,h1⟩, he, ?_, ?_⟩
  · rw [← bound_endpoint ha]
    exact right ha (sin_range ha) H ⟨ha.1,le_rfl⟩ h1 he.ge
  · intro y hy hn
    rcases hn.lt_or_gt with lt|gt
    · exact left ha (sin_range ha) hy H lt he.le
    · exact right ha (sin_range ha) H hy gt he.ge

theorem sphere_iff (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    (∀ x ∈ Ioc (0:ℝ) a, cos a / a ≤ bound (sin a) x) ↔ a * sin a ≤ cos a := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨z,hz,_,L,_⟩ := interior_minimum ha h
    exact L.not_ge (H z (Ioo_subset_Ioc_self hz))
  · intro h z hz
    rcases hz.2.eq_or_lt with rfl|lt
    · exact (bound_endpoint ha).ge
    · exact (sphere_minimum ha h ⟨hz.1,lt⟩).le


/-- The two analytic inputs are separated from the one-dimensional optimization.
Membership in S means that a normalized capacity is realized. -/
structure Realization (a : ℝ) (S : Set ℝ) : Prop where
  lower : ∀ c ∈ S, ∃ t ∈ Ioc (0:ℝ) a, bound (sin a) t ≤ c
  approach : ∀ t ∈ Ioc (0:ℝ) a, ∀ ε : ℝ, 0 < ε → ∃ c ∈ S, c < bound (sin a) t + ε

theorem sharp {S : Set ℝ} (m : Realization a S) (hx : x ∈ Ioc (0:ℝ) a)
    (h : ∀ y ∈ Ioc (0:ℝ) a, bound (sin a) x ≤ bound (sin a) y) :
    IsGLB S (bound (sin a) x) := by
  constructor
  · intro c hc
    obtain ⟨y,hy,L⟩ := m.lower c hc
    exact (h y hy).trans L
  · intro z hz
    by_contra! hlt
    obtain ⟨c,hc,L⟩ := m.approach x hx _ (sub_pos.mpr hlt)
    exact (hz hc).not_gt (by linarith)

theorem transition {S : Set ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2)) (m : Realization a S) :
    (∀ c ∈ S, cos a / a ≤ c) ↔ a * sin a ≤ cos a := by
  rw [← sphere_iff ha]
  constructor
  · intro h t ht
    by_contra! hlt
    obtain ⟨c,hc,L⟩ := m.approach t ht _ (sub_pos.mpr hlt)
    exact (h c hc).not_gt (by linarith)
  · intro h c hc
    obtain ⟨t,ht,L⟩ := m.lower c hc
    exact (h t ht).trans L

theorem sharp_alternative {S : Set ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2)) (m : Realization a S)
    (h : cos a < a * sin a) :
    ∃ t ∈ Ioo (0:ℝ) a, slope (sin a) t = 0 ∧ bound (sin a) t < cos a / a ∧
      IsGLB S (bound (sin a) t) := by
  obtain ⟨z,hz,eq,lt,mini⟩ := interior_minimum ha h
  refine ⟨z,hz,eq,lt,sharp m (Ioo_subset_Ioc_self hz) ?_⟩
  intro t ht
  rcases eq_or_ne t z with htz | htz
  · rw [htz]
  · exact (mini t ht htz).le

end Puthoff.Envelope

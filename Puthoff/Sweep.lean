import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
For the radial law in the variable x = 2r, the candidate intervals have
centre a(b) and half-width b. The two scalar equations in Data are the
differentiated endpoint balance and the derivative of the zeroth integral W.
Starting from these identities, the centre moves strictly to the right,
both endpoints move outwards, and the recovered mass increases strictly.
The turning-point integrals and their differentiation are paper arguments.
-/

noncomputable section
namespace Puthoff.Sweep

open Filter Topology Set

/-- A positive derivative gives strictly smaller values just to the left. -/
private theorem smaller_before {f : ℝ → ℝ} {x v : ℝ} (hx : 0 < x)
    (d : HasDerivAt f v x) (hv : 0 < v) : ∃ t ∈ Ioo 0 x, f t < f x := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp d).1.eventually
    (eventually_gt_nhds hv)
  obtain ⟨t, ht, hs⟩ := ((show ∀ᶠ t in 𝓝[<] x, t ∈ Ioo 0 x from Ioo_mem_nhdsLT hx).and h).exists
  rw [slope_def_field, div_pos_iff] at hs
  exact ⟨t, ht, sub_neg.mp (hs.resolve_left fun z =>
    (sub_neg.mpr ht.2).not_gt z.2).1⟩

/-- No first downward crossing of a level whose derivative points upwards. -/
private theorem barrier {f : ℝ → ℝ} {c : ℝ} (hc : c < f 0)
    (hf : ContinuousOn f (Ici 0))
    (h : ∀ x, 0 < x → f x = c → ∃ v, HasDerivAt f v x ∧ 0 < v)
    {b : ℝ} (hb : 0 < b) : c < f b := by
  by_contra! hle
  have hcpt : IsCompact {x ∈ Icc 0 b | f x ≤ c} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le
      (hf.mono Icc_subset_Ici_self) continuousOn_const) fun _ hx => hx.1
  obtain ⟨x, hx⟩ := hcpt.exists_isLeast ⟨b, ⟨hb.le, le_rfl⟩, hle⟩
  have hx0 : 0 < x := lt_of_le_of_ne hx.1.1.1 (by
    intro he
    exact hc.not_ge (he.symm ▸ hx.1.2))
  have he : f x = c := by
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc' hx0.le
      (hf.mono Icc_subset_Ici_self) (show c ∈ Icc (f x) (f 0) from ⟨hx.1.2, hc.le⟩)
    have hzx : z = x := le_antisymm hz.2
      (hx.2 ⟨⟨hz.1, hz.2.trans hx.1.1.2⟩, hez.le⟩)
    exact hzx ▸ hez
  obtain ⟨v, hd, hv⟩ := h x hx0 he
  obtain ⟨t, ht, ht'⟩ := smaller_before hx0 hd hv
  exact ht.2.not_ge (hx.2 ⟨⟨ht.1.le, ht.2.le.trans hx.1.1.2⟩, ht'.le.trans he.le⟩)

/-- The regular part of the slope equation, divided by b. -/
def acceleration (a b k u : ℝ) :=
  (b*(1-u^2) - u + b*u*(2*a*u-b-b*u^2)/k^2)/b

private lemma inward_left {a b k u : ℝ} (hab : b < a) (hb : 0 < b)
    (hu : -1 < u) (hu' : u ≤ 0) : 0 < acceleration a b k u := by
  have ha := hb.trans hab
  have ht : 2*a*u-b-b*u^2 < 0 := by
    have hu0 := mul_nonpos_of_nonneg_of_nonpos ha.le hu'
    linarith [mul_nonneg hb.le (sq_nonneg u)]
  have hs : 0 < 1-u^2 := by nlinarith
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr (hu'.trans_lt (mul_pos hb hs)))
    (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hb.le hu') ht.le) (sq_nonneg _))) hb

private lemma inward_right {a b k : ℝ} (hab : b < a) (hb : 0 < b) (hk : 0 < k)
    (hks : k^2 = a^2-b^2) : acceleration a b k 1 < 0 := by
  have he : acceleration a b k 1 = -(a-b)^2 / (k^2*b) := by
    unfold acceleration
    field_simp
    linarith
  rw [he]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (sub_pos.mpr hab) _)) (by positivity)

variable {a k u W : ℝ → ℝ}

/-- The regular solution of the slope equation cannot escape the open strip.
Continuity at the origin suffices; no second derivative there is assumed. -/
theorem strip (hu : ContinuousOn u (Ici 0)) (hz : u 0 = 0)
    (hab : ∀ b, 0 < b → b < a b) (hk : ∀ b, 0 < b → 0 < k b)
    (hks : ∀ b, 0 < b → (k b)^2 = (a b)^2-b^2)
    (eq : ∀ b, 0 < b → HasDerivAt u (acceleration (a b) b (k b) (u b)) b)
    {b : ℝ} (hb : 0 < b) : u b ∈ Ioo (0:ℝ) 1 := by
  have hn : ∀ t, 0 < t → 0 ≤ u t := by
    intro t ht
    by_contra! hneg
    let c := max (u t) (-1/2)
    have hc : c < 0 := max_lt hneg (by norm_num)
    have hl : -1 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h0 : c < u 0 := by rwa [hz]
    apply (le_max_left (u t) (-1/2)).not_gt
    apply barrier h0 hu _ ht
    intro x hx hxe
    exact ⟨_, eq x hx, inward_left (hab x hx) hx (hxe.symm ▸ hl) (hxe.le.trans hc.le)⟩
  constructor
  · by_contra! hneg
    obtain ⟨t, ht, ht'⟩ := smaller_before hb (eq b hb)
      (inward_left (hab b hb) hb (by linarith [hn b hb]) hneg)
    exact (hn t ht.1).not_gt (ht'.trans_le hneg)
  · have hc : (0 : ℝ) < 1-u 0 := by rw [hz]; norm_num
    apply sub_pos.mp
    refine barrier (f := fun x => 1-u x) hc (continuousOn_const.sub hu) ?_ hb
    intro x hx hx'
    have h1 : u x = 1 := by dsimp at hx'; linarith
    refine ⟨_, (eq x hx).const_sub 1, ?_⟩
    rw [h1]
    exact neg_pos.mpr (inward_right (hab x hx) hx (hk x hx) (hks x hx))

/-- Analytic inputs along the zero set of the signed tail integral A.
The last two hypotheses say 0=A_a u+A_b and W'=W_a u+W_b, using
A_a=W, b A_b=k²W−k and W_a=1/k−W, b W_b=−a W_a on A=0. -/
structure Data (a u k W : ℝ → ℝ) : Prop where
  center : ContinuousOn a (Ici 0)
  speed : ContinuousOn u (Ici 0)
  start : u 0 = 0
  regular : ∀ b, 0 < b → b < a b
  rootPos : ∀ b, 0 < b → 0 < k b
  rootSq : ∀ b, 0 < b → (k b)^2 = (a b)^2 - b^2
  positive : ∀ b, 0 < b → 0 < W b
  da : ∀ b, 0 < b → HasDerivAt a (u b) b
  balance : ∀ b, 0 < b → W b * u b + ((k b)^2*W b-k b)/b = 0
  dW : ∀ b, 0 < b → HasDerivAt W ((u b-a b/b)*(1/k b-W b)) b

variable {b : ℝ}

theorem Data.root_deriv (D : Data a u k W) (hb : 0 < b) :
    HasDerivAt k ((a b*u b-b)/k b) b := by
  have hk := D.rootPos b hb
  have hsq := D.rootSq b hb
  have h := (((D.da b hb).fun_pow 2).fun_sub ((hasDerivAt_id' b).fun_pow 2)).sqrt
    (by rw [← hsq]; positivity)
  rw [← hsq, Real.sqrt_sq hk.le] at h
  convert h.congr_of_eventuallyEq (f₁ := k) ?_ using 1
  · field_simp
    ring
  · filter_upwards [eventually_gt_nhds hb] with x hx
    rw [← D.rootSq x hx, Real.sqrt_sq (D.rootPos x hx).le]

theorem Data.ratio (D : Data a u k W) (hb : 0 < b) :
    k b/W b = (k b)^2+b*u b := by
  have H := D.balance b hb
  field_simp at H
  rw [div_eq_iff (D.positive b hb).ne']
  linarith

theorem Data.weight_deriv (D : Data a u k W) (hb : 0 < b) :
    HasDerivAt W ((-u b*(a b-b*u b)/(k b)^2)*W b) b := by
  have hk := D.rootPos b hb
  have H := (div_eq_iff (D.positive b hb).ne').mp (D.ratio hb)
  have he : 1/k b-W b = b*u b*W b/(k b)^2 := by
    field_simp
    linarith
  have hw := D.dW b hb
  rw [he] at hw
  convert hw using 1
  field_simp
  ring

private lemma ratio_deriv_value {a b k u w : ℝ} (hk : 0 < k) (hw : 0 < w)
    (h : k/w = k^2+b*u) :
    (((a*u-b)/k)*w - k*((-u*(a-b*u)/k^2)*w))/w^2 =
      (k^2+b*u)*((a*u-b)/k^2 + u*(a-b*u)/k^2) := by
  rw [← h]
  field_simp
  ring

/-- Eliminate both integrals and differentiate the centre speed. -/
theorem Data.slope_equation (D : Data a u k W) (hb : 0 < b) :
    HasDerivAt u (acceleration (a b) b (k b) (u b)) b := by
  have dk := D.root_deriv hb
  have hk := D.rootPos b hb
  have hw := D.positive b hb
  have dr := dk.fun_div (D.weight_deriv hb) hw.ne'
  rw [ratio_deriv_value hk hw (D.ratio hb)] at dr
  have h := (dr.fun_sub (dk.fun_pow 2)).fun_div (hasDerivAt_id' b) hb.ne'
  have he : u =ᶠ[𝓝 b] (fun x => (k x/W x - (k x)^2)/x) := by
    filter_upwards [eventually_gt_nhds hb] with x hx
    rw [D.ratio hx]
    field_simp
    ring
  convert h.congr_of_eventuallyEq he using 1
  rw [D.ratio hb]
  unfold acceleration
  field_simp
  ring

theorem Data.speed_bounds (D : Data a u k W) (hb : 0 < b) :
    u b ∈ Ioo (0:ℝ) 1 :=
  strip D.speed D.start D.regular D.rootPos D.rootSq
    (fun _ hx => D.slope_equation hx) hb

/-- Mass of the interval sweep up to the current width. -/
def mass (a k W : ℝ → ℝ) (b : ℝ) : ℝ := 1-((a b+(k b)^2)*W b-k b)

private lemma mass_deriv_value {a b k u w : ℝ} (hk : 0 < k) (hw : 0 < w)
    (h : k/w = k^2+b*u) (hs : k^2=a^2-b^2) :
    -((u+2*k^(2-1)*((a*u-b)/k))*w +
      (a+k^2)*((-u*(a-b*u)/k^2)*w) - (a*u-b)/k) = b*w*(1-u^2) := by
  have h1 := (div_eq_iff hw.ne').mp h
  field_simp
  linear_combination (a*u-b)*h1 - u*w*hs

theorem Data.mass_deriv (D : Data a u k W) (hb : 0 < b) :
    HasDerivAt (mass a k W) (b*W b*(1-(u b)^2)) b := by
  have dk := D.root_deriv hb
  have h := ((((D.da b hb).fun_add (dk.fun_pow 2)).fun_mul
    (D.weight_deriv hb)).fun_sub dk).const_sub 1
  convert h using 1
  exact (mass_deriv_value (D.rootPos b hb) (D.positive b hb)
    (D.ratio hb) (D.rootSq b hb)).symm

theorem Data.mass_rate_pos (D : Data a u k W) (hb : 0 < b) :
    0 < b*W b*(1-(u b)^2) := by
  obtain ⟨hl, hh⟩ := D.speed_bounds hb
  exact mul_pos (mul_pos hb (D.positive b hb)) (by nlinarith)

theorem Data.centers (D : Data a u k W) : StrictMonoOn a (Ici (0:ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := u) (convex_Ici 0) D.center
  · rw [interior_Ici]
    exact fun x hx => (D.da x hx).hasDerivWithinAt
  · rw [interior_Ici]
    exact fun _ hx => (D.speed_bounds hx).1

theorem Data.left (D : Data a u k W) :
    StrictAntiOn (fun x => a x - x) (Ici (0:ℝ)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => u x-1) (convex_Ici 0)
    (D.center.sub (continuousOn_id' _))
  · rw [interior_Ici]
    exact fun x hx => ((D.da x hx).fun_sub (hasDerivAt_id' x)).hasDerivWithinAt
  · rw [interior_Ici]
    exact fun _ hx => sub_neg.mpr (D.speed_bounds hx).2

theorem Data.right (D : Data a u k W) :
    StrictMonoOn (fun x => a x + x) (Ici (0:ℝ)) :=
  fun _ hx _ hy h => add_lt_add (D.centers hx hy h) h

theorem Data.mass_increases (D : Data a u k W) :
    StrictMonoOn (mass a k W) (Ioi (0:ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => x*W x*(1-(u x)^2))
    (convex_Ioi 0)
  · exact fun _ hx => (D.mass_deriv hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (D.mass_deriv (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => D.mass_rate_pos (interior_subset hx)

/-- Every narrower interval lies strictly inside the next one and has
a smaller centre. The mixing measure assigns positive mass to each band. -/
theorem Data.nested (D : Data a u k W) {c : ℝ} (hb : 0 < b) (hbc : b < c) :
    Icc (a b-b) (a b+b) ⊆ Ioo (a c-c) (a c+c) ∧
    a b < a c ∧ mass a k W b < mass a k W c := by
  have hc := hb.trans hbc
  refine ⟨?_, D.centers hb.le hc.le hbc, D.mass_increases hb hc hbc⟩
  exact fun _ hx => ⟨lt_of_lt_of_le (D.left hb.le hc.le hbc) hx.1,
    lt_of_le_of_lt hx.2 (D.right hb.le hc.le hbc)⟩

open MeasureTheory Real

/-- The probability density in the half-width b. -/
def rate (u W : ℝ → ℝ) (b : ℝ) : ℝ := b*W b*(1-(u b)^2)

/-- The endpoint values of the mass suffice to normalize the sweep. -/
theorem Data.normalized (D : Data a u k W)
    (mc : ContinuousWithinAt (mass a k W) (Ici 0) 0) (m0 : mass a k W 0 = 0)
    (mLim : Tendsto (mass a k W) atTop (𝓝 1)) :
    IntegrableOn (rate u W) (Ioi 0) ∧ (∫ b in Ioi 0, rate u W b) = 1 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (mass a k W) (rate u W x) x :=
    fun _ hx => D.mass_deriv hx
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ rate u W x := fun _ hx => (D.mass_rate_pos hx).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg mc hd hp mLim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg mc hd hp mLim, m0, sub_zero]

/-- At the negative argument −s, the absolute value of the reciprocal
Stieltjes transform of the arcsine law on [a−b,a+b]. -/
def distance (a : ℝ → ℝ) (s b : ℝ) : ℝ := √((s+a b)^2-b^2)

variable {s : ℝ}

lemma Data.dist_sq (D : Data a u k W) (hb : 0 < b) (hs : 0 < s) :
    0 < (s+a b)^2-b^2 := by
  have h := D.regular b hb
  nlinarith

lemma Data.dist_pos (D : Data a u k W) (hb : 0 < b) (hs : 0 < s) :
    0 < distance a s b := sqrt_pos.mpr (D.dist_sq hb hs)

lemma Data.dist_deriv (D : Data a u k W) (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (distance a s) (((s+a b)*u b-b)/distance a s b) b := by
  have h := ((((D.da b hb).const_add s).fun_pow 2).fun_sub
    ((hasDerivAt_id' b).fun_pow 2)).sqrt (D.dist_sq hb hs).ne'
  convert h using 1
  unfold distance
  have hx := sqrt_pos.mpr (D.dist_sq hb hs)
  field_simp
  ring

/-- Signed remainder. The sign is chosen so its derivative is positive. -/
def remainder (a k W h : ℝ → ℝ) (s b : ℝ) : ℝ :=
  (h b-(1-mass a k W b))/distance a s b

/-- Differentiate the quotient. The two exterior integral terms cancel. -/
theorem Data.transform_deriv (D : Data a u k W) {h : ℝ → ℝ} {J : ℝ}
    (hb : 0 < b) (hs : 0 < s)
    (val : h b = 1-mass a k W b+(distance a s b)^2*J)
    (hd : HasDerivAt h (((s+a b)*u b-b)*J) b) :
    HasDerivAt (remainder a k W h s) (rate u W b/distance a s b) b := by
  have hpos := D.dist_pos hb hs
  have hm := D.mass_deriv hb
  have hg := (hd.fun_sub (hm.const_sub 1)).fun_div (D.dist_deriv hb hs) hpos.ne'
  convert hg using 1
  rw [val]
  unfold rate
  field_simp
  ring

/-- Integrating the signed quotient from zero to infinity recovers the
Stieltjes transform at s. Analytic inputs are the two exterior identities
and the endpoint data, not a decomposition of the prescribed measure. -/
theorem Data.transform (D : Data a u k W) {h J : ℝ → ℝ} {G : ℝ} (hs : 0 < s)
    (val : ∀ b, 0 < b → h b = 1-mass a k W b+(distance a s b)^2*J b)
    (hd : ∀ b, 0 < b → HasDerivAt h (((s+a b)*u b-b)*J b) b)
    (hc : ContinuousWithinAt (remainder a k W h s) (Ici 0) 0)
    (h0 : remainder a k W h s 0 = -G)
    (hLim : Tendsto (remainder a k W h s) atTop (𝓝 0)) :
    (∫ b in Ioi 0, rate u W b/distance a s b) = G := by
  have dh : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (remainder a k W h s)
      (rate u W x/distance a s x) x :=
    fun x hx => D.transform_deriv hx hs (val x hx) (hd x hx)
  have dn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ rate u W x/distance a s x :=
    fun _ hx => (div_pos (D.mass_rate_pos hx) (D.dist_pos hx hs)).le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc dh dn hLim, h0, zero_sub, neg_neg]

section Exterior

/-- Abstract form of the signed density outside [c−b,c+b]. In the
application w is the inverse signed square root, set to zero in the gap.
The pointwise inequality is simply |x−c| ≥ b on this exterior. -/
structure Exterior (μ : Measure ℝ) (w : ℝ → ℝ) (c b C : ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  sign : ∀ᵐ x ∂μ, b * |w x| ≤ (x-c)*w x
  meas : Measurable w
  integ : Integrable w μ
  moment : Integrable (fun x => (x-c)*w x) μ
  zero : (∫ x, w x ∂μ) = 0
  first : (∫ x, (x-c)*w x ∂μ) = C

variable {μ : Measure ℝ} {w : ℝ → ℝ} {c C : ℝ}

/-- The auxiliary integral in the cancellation. -/
def aux (μ : Measure ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ x, w x/(s+x) ∂μ

lemma Exterior.aux_int (e : Exterior μ w c b C) (hs : 0 < s) :
    Integrable (fun x => w x/(s+x)) μ := by
  refine (e.integ.abs.div_const s).mono'
    (e.meas.div (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  filter_upwards [e.support] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < s+x)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hs (by linarith)

lemma Exterior.aux_bound (e : Exterior μ w c b C) (hs : 0 < s) (hb : 0 < b) :
    b*s*|aux μ w s| ≤ C := by
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x => w x/(s+x))
  rw [Real.norm_eq_abs] at hn
  apply le_trans (mul_le_mul_of_nonneg_left hn (mul_pos hb hs).le)
  rw [← integral_const_mul, ← e.first]
  apply integral_mono_ae (((e.aux_int hs).norm).const_mul _) e.moment
  filter_upwards [e.support, e.sign] with x hx he
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < s+x)]
  apply le_trans _ he
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s+x)]
  nlinarith [mul_nonneg (mul_nonneg hb.le (abs_nonneg (w x))) hx]

lemma Exterior.value (e : Exterior μ w c b C) (hs : 0 < s) :
    (∫ x, ((x-c)^2-b^2)*w x/(s+x) ∂μ) =
      C+((s+c)^2-b^2)*aux μ w s := by
  calc
    _ = ∫ x, ((x-c)*w x-(s+c)*w x)+((s+c)^2-b^2)*(w x/(s+x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [e.support] with x hx
      have hp : 0 < s+x := by linarith
      field_simp
      ring
    _ = _ := by
      have hi : Integrable (fun x => (x-c)*w x-(s+c)*w x) μ := e.moment.sub (e.integ.const_mul _)
      rw [integral_add hi ((e.aux_int hs).const_mul _),
        integral_sub e.moment (e.integ.const_mul _), integral_const_mul, integral_const_mul,
        e.zero, e.first, mul_zero, sub_zero]
      rfl

lemma Exterior.derivative_value (e : Exterior μ w c b C) (hs : 0 < s) (v : ℝ) :
    (∫ x, (-(x-c)*v-b)*w x/(s+x) ∂μ) = ((s+c)*v-b)*aux μ w s := by
  calc
    _ = ∫ x, ((s+c)*v-b)*(w x/(s+x))-v*w x ∂μ := by
      apply integral_congr_ae
      filter_upwards [e.support] with x hx
      have hp : 0 < s+x := by linarith
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((e.aux_int hs).const_mul _) (e.integ.const_mul _),
        integral_const_mul, integral_const_mul, e.zero, mul_zero, sub_zero]
      rfl

end Exterior

section Recovery

variable {μ : Measure ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}

/-- The tail vanishes because d/b is bounded and the unswept mass
tends to zero. No endpoint regularity at infinity is used. -/
theorem Data.remainder_limit (D : Data a u k W) (hs : 0 < s) (ha : 0 < a 0)
    (mLim : Tendsto (mass a k W) atTop (𝓝 1))
    (ext : ∀ b, 0 < b → Exterior μ (w b) (a b) b (1-mass a k W b))
    (hv : ∀ b, 0 < b → h b = 1-mass a k W b+(distance a s b)^2*aux μ (w b) s) :
    Tendsto (remainder a k W h s) atTop (𝓝 0) := by
  let L := (s+a 0+1)/s
  have hp : 0 < L := by unfold L; positivity
  have hl : Tendsto (fun b => L*(1-mass a k W b)) atTop (𝓝 0) := by
    simpa using (mLim.const_sub (1:ℝ)).const_mul L
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun x => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hd := D.dist_pos hx0 hs
  have bound : distance a s x ≤ L * (x*s) := by
    have h1 := D.left (left_mem_Ici (a := (0:ℝ))) hx0.le hx0
    dsimp at h1
    have h2 := D.regular x hx0
    have he : L*(x*s) = (s+a 0+1)*x := by
      unfold L
      field_simp
    rw [he]
    apply le_trans (b := s+a x)
    · apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, sub_le_self _ (sq_nonneg _)⟩
    · nlinarith [mul_pos (add_pos hs ha) (sub_pos.mpr hx)]
  have he : remainder a k W h s x = distance a s x * aux μ (w x) s := by
    unfold remainder
    rw [hv x hx0]
    field_simp
    ring
  dsimp only [Function.comp_apply]
  rw [he, abs_mul, abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_right bound (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ext x hx0).aux_bound hs hx0) hp.le

/-- Recover the Stieltjes transform from the exterior data. The sole
differentiation under an integral is explicitly the hypothesis hd. -/
theorem Data.recovery (D : Data a u k W) (hs : 0 < s) (ha : 0 < a 0)
    [IsProbabilityMeasure μ] (supp : ∀ᵐ x ∂μ, 0 ≤ x)
    (mc : ContinuousWithinAt (mass a k W) (Ici 0) 0) (m0 : mass a k W 0 = 0)
    (mLim : Tendsto (mass a k W) atTop (𝓝 1))
    (ext : ∀ b, 0 < b → Exterior μ (w b) (a b) b (1-mass a k W b))
    (hc : ContinuousWithinAt h (Ici 0) 0)
    (h0 : h 0 = ∫ x, (x-a 0)/(s+x) ∂μ)
    (hv : ∀ b, 0 < b → h b = ∫ x, ((x-a b)^2-b^2)*w b x/(s+x) ∂μ)
    (hd : ∀ b, 0 < b → HasDerivAt h
      (∫ x, (-(x-a b)*u b-b)*w b x/(s+x) ∂μ) b) :
    (∫ b in Ioi 0, rate u W b/distance a s b) = ∫ x, 1/(s+x) ∂μ := by
  have val : ∀ x, 0 < x → h x = 1-mass a k W x+(distance a s x)^2*aux μ (w x) s := by
    intro x hx
    rw [hv x hx, (ext x hx).value hs]
    unfold distance
    rw [Real.sq_sqrt (D.dist_sq hx hs).le]
  have e0 : distance a s 0 = s+a 0 := by
    unfold distance
    rw [sq (0:ℝ), zero_mul, sub_zero, Real.sqrt_sq (add_pos hs ha).le]
  refine D.transform hs val ?_ ?_ ?_ (D.remainder_limit hs ha mLim ext val)
  · intro x hx
    exact (hd x hx).congr_deriv ((ext x hx).derivative_value hs _)
  · have dc : ContinuousWithinAt (distance a s) (Ici 0) 0 :=
      ((((continuousWithinAt_const.add (D.center 0 left_mem_Ici)).pow 2).sub
        (continuousWithinAt_id.pow 2))).sqrt
    exact (hc.sub (continuousWithinAt_const.sub mc)).div dc (e0 ▸ (add_pos hs ha).ne')
  · have hp : Integrable (fun x => 1/(s+x)) μ := by
      refine (integrable_const (1/s)).mono'
        (measurable_const.div (measurable_const.add measurable_id)).aestronglyMeasurable ?_
      filter_upwards [supp] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/(s+x))]
      exact div_le_div_of_nonneg_left (by norm_num) hs (by linarith)
    have hstart : h 0 = 1-(s+a 0)*(∫ x, 1/(s+x) ∂μ) := by
      rw [h0, ← integral_const_mul]
      have hconst : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1 := by simp
      calc
        _ = ∫ x, 1-(s+a 0)*(1/(s+x)) ∂μ := by
          apply integral_congr_ae
          filter_upwards [supp] with x hx
          have hxs : 0 < s+x := by positivity
          field_simp
          ring
        _ = _ := by rw [integral_sub (integrable_const _) (hp.const_mul _), hconst]
    unfold remainder
    rw [hstart, m0, e0]
    field_simp
    ring

end Recovery

end Puthoff.Sweep

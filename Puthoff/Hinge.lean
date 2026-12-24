import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# The one-orbit hinge inequality

The signed radical of a test interval is averaged against the arcsine
density of an orbit. Horizontal slices of the two lobes have endpoints
given by one quadratic. Their difference is controlled by the sum of
the roots, with equality for an orbit enclosing the test interval.
-/

open MeasureTheory Set Real Filter
noncomputable section
namespace Puthoff.Hinge

/-- Boundary value of the signed square root attached to [l,h]. -/
def radical (l h x : ℝ) : ℝ :=
  if h < x then √((x-l)*(x-h)) else if x < l then -√((x-l)*(x-h)) else 0

/-- Uniform eccentric anomaly gives the arcsine law on [a-b,a+b].
The circular orbit is the point mass at a. -/
def orbit (a b s d : ℝ) : ℝ :=
  if b = 0 then radical (s-d) (s+d) a else
    (∫ x in Ioo (a-b) (a+b), radical (s-d) (s+d) x / √((x-(a-b))*((a+b)-x))) / π

private def plus (l h p q x : ℝ) : ℝ :=
  if h < x then √((x-l)*(x-h)) / √((x-p)*(q-x)) else 0

private def minus (l h p q x : ℝ) : ℝ :=
  if x < l then √((x-l)*(x-h)) / √((x-p)*(q-x)) else 0

private def tail (p q : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (volume.restrict (Ioo p q)).real {x | t < f x}

variable {l h p q t : ℝ}

private theorem plus_meas : Measurable (plus l h p q) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem minus_meas : Measurable (minus l h p q) :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem plus_nn (x : ℝ) : 0 ≤ plus l h p q x := by
  unfold plus
  split <;> positivity

private theorem minus_nn (x : ℝ) : 0 ≤ minus l h p q x := by
  unfold minus
  split <;> positivity

private theorem cake {f : ℝ → ℝ} (mf : Measurable f) (nf : ∀ x, 0 ≤ f x)
    {c : ℝ} (bound : ∀ t : ℝ, 0 < t → tail p q f t ≤ c * (1+t^2)⁻¹) :
    IntegrableOn f (Ioo p q) ∧ IntegrableOn (tail p q f) (Ioi 0) ∧
    (∫ x in Ioo p q, f x) = ∫ t in Ioi 0, tail p q f t := by
  let μ : Measure ℝ := volume.restrict (Ioo p q)
  have nn : 0 ≤ᵐ[μ] f := Eventually.of_forall nf
  have mt : Measurable (tail p q f) :=
    Measurable.ennreal_toReal (Antitone.measurable
      (f := fun t => μ {x | t < f x})
      (fun _ _ hst => measure_mono (fun _ hv => lt_of_le_of_lt hst hv)))
  have it : IntegrableOn (tail p q f) (Ioi 0) := by
    refine (integrable_inv_one_add_sq.integrableOn.const_mul c).mono'
      mt.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail p q f t from ENNReal.toReal_nonneg)]
    exact bound t ht
  have iff' : Integrable f μ := by
    refine ⟨mf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_lt μ nn mf.aemeasurable]
    have hfin : IsFiniteMeasure μ := by unfold μ; infer_instance
    have eq : (fun t => μ {x | t < f x}) = fun t => ENNReal.ofReal (tail p q f t) := by
      funext t
      exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [eq]
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mp it.2
  exact ⟨iff', it, iff'.integral_eq_integral_meas_lt nn⟩

private def poly (l h p q t x : ℝ) : ℝ :=
  (x-l)*(x-h) - t^2*(x-p)*(q-x)

private theorem test {x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo p q) :
    t < √((x-l)*(x-h)) / √((x-p)*(q-x)) ↔ 0 < poly l h p q t x := by
  have d : 0 < (x-p)*(q-x) := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  rw [lt_div_iff₀ (sqrt_pos_of_pos d), Real.lt_sqrt (by positivity), mul_pow,
    Real.sq_sqrt d.le]
  unfold poly
  rw [sub_pos]
  ring_nf

/-- Complete the square at the right endpoint of the test interval. -/
private theorem roots (ht : 0 < t) (lh : l ≤ h) (ph : p ≤ h) (hq : h ≤ q) (pq : p < q) :
    ∃ u v : ℝ, u ≤ h ∧ h ≤ v ∧ v ≤ q ∧ (p ≤ l → p ≤ u) ∧
      (u + v) * (1+t^2) = l + h + t^2*(p+q) ∧
      ∀ x, poly l h p q t x = (1+t^2)*(x-u)*(x-v) := by
  let k := 1+t^2
  let c := (l+h+t^2*(p+q))/(2*k)
  have hk : 0 < k := by unfold k; positivity
  have hc : (2*c)*k = l+h+t^2*(p+q) := by unfold c; field_simp
  let d := √((h-c)^2 + t^2*(h-p)*(q-h)/k)
  have hl : |h-c| ≤ d := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have : 0 ≤ t^2*(h-p)*(q-h)/k :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ph))
        (sub_nonneg.mpr hq)) hk.le
    linarith
  obtain ⟨hm,hM⟩ := abs_le.mp hl
  let u := c-d
  let v := c+d
  have uh : u ≤ h := by unfold u; linarith
  have hv : h ≤ v := by unfold v; linarith
  have hs : (u+v)*k = l+h+t^2*(p+q) := by
    rw [show u+v=2*c by unfold u v; ring]
    exact hc
  have hd : k*d^2 = k*(h-c)^2 + t^2*(h-p)*(q-h) := by
    have hd0 : 0 ≤ t^2*(h-p)*(q-h) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ph)) (sub_nonneg.mpr hq)
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have factor : ∀ x, poly l h p q t x = (1+t^2)*(x-u)*(x-v) := by
    intro x
    unfold poly u v
    unfold k at hd hc
    linear_combination hd + (x-h)*hc
  refine ⟨u,v,uh,hv,?_,?_,hs,factor⟩
  · have hq' : 0 ≤ poly l h p q t q := by
      unfold poly
      rw [sub_self, mul_zero, sub_zero]
      exact mul_nonneg (by linarith) (by linarith)
    rw [factor] at hq'
    rcases (uh.trans hq).eq_or_lt with he|hlt
    · have hsum : (u+v)*k ≤ (2*q)*k := by
        rw [hs]
        unfold k
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr pq.le)]
      linarith [(le_of_mul_le_mul_right hsum hk)]
    · by_contra! h
      exact (mul_neg_of_pos_of_neg (mul_pos hk (sub_pos.mpr hlt)) (sub_neg.mpr h)).not_ge hq'
  · intro pl
    have hp' : 0 ≤ poly l h p q t p := by
      unfold poly
      rw [sub_self, mul_zero, zero_mul, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    rw [factor] at hp'
    rcases (ph.trans hv).eq_or_lt with he|hlt
    · have hsum : (2*p)*k ≤ (u+v)*k := by
        rw [hs]
        unfold k
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr pq.le)]
      linarith [(le_of_mul_le_mul_right hsum hk)]
    · by_contra! h
      exact (mul_neg_of_pos_of_neg (mul_pos hk (sub_pos.mpr h)) (sub_neg.mpr hlt)).not_ge hp'

/-- The superlevel sets inside (p,q) are exactly (v,q) and (p,u). If
the left root falls below p, the latter set is empty. -/
private theorem levels (ht : 0 < t) (lh : l ≤ h) (ph : p ≤ h) (hq : h ≤ q) (pq : p < q) :
    let P := tail p q (plus l h p q) t
    let N := tail p q (minus l h p q) t
    N ≤ (q-p) * (1+t^2)⁻¹ ∧
    P - N ≤ (p+q-l-h) * (1+t^2)⁻¹ ∧
    (p ≤ l → P - N = (p+q-l-h) * (1+t^2)⁻¹) := by
  obtain ⟨u,v,uh,hv,vq,pu,sum,fac⟩ := roots ht lh ph hq pq
  have hk : 0 < 1+t^2 := by positivity
  have pos : {x | t < plus l h p q x} ∩ Ioo p q = Ioo v q := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      change t < plus l h p q x at hx
      unfold plus at hx
      split_ifs at hx with hh
      · rw [test ht hx', fac] at hx
        exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left
          (mul_pos hk (sub_pos.mpr (uh.trans_lt hh)))).mp hx), hx'.2⟩
      · exact absurd hx ht.le.not_gt
    · intro hx
      have hh := hv.trans_lt hx.1
      have hx' : x ∈ Ioo p q := ⟨ph.trans_lt hh,hx.2⟩
      refine ⟨?_,hx'⟩
      change t < plus l h p q x
      rw [plus, if_pos hh, test ht hx', fac]
      exact mul_pos (mul_pos hk (sub_pos.mpr (uh.trans_lt hh))) (sub_pos.mpr hx.1)
  have neg : {x | t < minus l h p q x} ∩ Ioo p q = Ioo p u := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      change t < minus l h p q x at hx
      unfold minus at hx
      split_ifs at hx with hh
      · rw [test ht hx', fac] at hx
        refine ⟨hx'.1,?_⟩
        by_contra! h
        have h1 := mul_nonneg hk.le (sub_nonneg.mpr h)
        have h2 : x-v ≤ 0 := by linarith
        exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos h1 h2)
      · exact absurd hx ht.le.not_gt
    · intro hx
      have hx' : x ∈ Ioo p q := ⟨hx.1,(hx.2.trans_le uh).trans_le hq⟩
      have hpoly : 0 < poly l h p q t x := by
        rw [fac]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (sub_neg.mpr hx.2))
          (sub_neg.mpr ((hx.2.trans_le uh).trans_le hv))
      have xl : x < l := by
        by_contra! hl
        have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
          (sub_nonpos.mpr (hx.2.le.trans uh))
        have h2 := mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hx'.1.le))
          (sub_nonneg.mpr hx'.2.le)
        exact hpoly.not_ge (sub_nonpos.mpr (h1.trans h2))
      refine ⟨?_,hx'⟩
      change t < minus l h p q x
      rw [minus, if_pos xl, test ht hx']
      exact hpoly
  have tr : tail p q (plus l h p q) t = q-v := by
    rw [tail, measureReal_restrict_apply (measurableSet_lt measurable_const plus_meas),
      pos, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr vq)]
  have tl : tail p q (minus l h p q) t = max (u-p) 0 := by
    rw [tail, measureReal_restrict_apply (measurableSet_lt measurable_const minus_meas),
      neg, Real.volume_real_Ioo]
  have ul : p < u → u ≤ l := by
    intro hp
    by_contra! hlt
    let x := (max p l + u)/2
    have xu : x < u := by unfold x; linarith [max_lt hp hlt]
    have px : p < x := by unfold x; linarith [le_max_left p l]
    have lx : l < x := by unfold x; linarith [le_max_right p l]
    have hx : x ∈ Ioo p u := ⟨px,xu⟩
    rw [← neg] at hx
    have hx' : t < minus l h p q x := hx.1
    rw [minus, if_neg lx.not_gt] at hx'
    linarith
  have hviet : q-v-(u-p) = (p+q-l-h)*(1+t^2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hk.ne']
    linarith
  dsimp only
  rw [tr,tl]
  refine ⟨?_, by linarith [le_max_left (u-p) (0:ℝ)], fun pl => ?_⟩
  · rcases le_or_gt u p with hup|hup
    · rw [max_eq_right (sub_nonpos.mpr hup)]
      exact mul_nonneg (sub_nonneg.mpr pq.le) (by positivity)
    have uq : u < q := by
      by_contra! h
      have ev : v = q := by linarith
      have eu : u = q := by linarith
      rw [eu,ev] at sum
      nlinarith [mul_pos (sq_pos_of_pos ht) (sub_pos.mpr pq)]
    have hu := fac u
    unfold poly at hu
    rw [sub_self, mul_zero, zero_mul] at hu
    have h1 : (u-l)*(u-h) ≤ (q-u)^2 := by
      rw [show (u-l)*(u-h) = (l-u)*(h-u) by ring, sq]
      exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr uh) (by linarith)
    rw [max_eq_left (sub_nonneg.mpr hup.le), ← div_eq_mul_inv, le_div_iff₀ hk]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr uq)
    linarith
  · rw [max_eq_left (sub_nonneg.mpr (pu pl))]
    exact hviet

private def integrand (l h p q x : ℝ) : ℝ :=
  radical l h x / √((x-p)*(q-x))

private theorem split_integrand (lh : l ≤ h) :
    integrand l h p q = fun x => plus l h p q x - minus l h p q x := by
  ext x
  unfold integrand radical plus minus
  split_ifs <;> first | linarith | simp [neg_div]

/-- Layer cake turns the signed radical into the difference of the
two widths. Viète's identity then leaves a single arctangent integral. -/
private theorem sliced (lh : l ≤ h) (ph : p ≤ h) (hq : h ≤ q) (pq : p < q) :
    IntegrableOn (integrand l h p q) (Ioo p q) ∧
    (∫ x in Ioo p q, integrand l h p q x) / π ≤ (p+q-l-h)/2 ∧
    (p ≤ l → (∫ x in Ioo p q, integrand l h p q x) / π = (p+q-l-h)/2) := by
  have hn := cake (minus_meas (l := l) (h := h) (p := p) (q := q)) minus_nn
      (p := p) (q := q) (c := q-p) (fun _ ht => (levels ht lh ph hq pq).1)
  have hp := cake (plus_meas (l := l) (h := h) (p := p) (q := q)) plus_nn
      (p := p) (q := q) (c := 2*q-l-h) (by
        intro t ht
        have h1 := (levels ht lh ph hq pq).1
        have h2 := (levels ht lh ph hq pq).2.1
        linarith)
  have eq : (∫ x in Ioo p q, integrand l h p q x) =
      ∫ t in Ioi 0, tail p q (plus l h p q) t - tail p q (minus l h p q) t := by
    rw [split_integrand lh, integral_sub hp.1 hn.1, hp.2.2, hn.2.2,
      integral_sub hp.2.1 hn.2.1]
  have area : (∫ t in Ioi (0 : ℝ), (p+q-l-h) * (1+t^2)⁻¹) / π = (p+q-l-h)/2 := by
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
    have := Real.pi_pos
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · rw [split_integrand lh]
    exact hp.1.sub hn.1
  · rw [eq, ← area]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    refine integral_mono_ae (hp.2.1.sub hn.2.1)
      (integrable_inv_one_add_sq.integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (levels ht lh ph hq pq).2.1
  · intro pl
    rw [eq, ← area]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact (levels ht lh ph hq pq).2.2 pl

private theorem linear (y x : ℝ) : radical y y x = x-y := by
  unfold radical
  rw [← sq, Real.sqrt_sq_eq_abs]
  split_ifs with h h'
  · exact abs_of_pos (sub_pos.mpr h)
  · rw [abs_of_neg (sub_neg.mpr h'),neg_neg]
  · linarith

private theorem endpoint (pq : p < q) {y : ℝ} (hy : y ∈ Icc p q) :
    IntegrableOn (fun x => (x-y) / √((x-p)*(q-x))) (Ioo p q) ∧
    (∫ x in Ioo p q, (x-y) / √((x-p)*(q-x))) / π = (p+q)/2-y := by
  have hp := sliced le_rfl hy.1 hy.2 pq
  have ip := hp.1
  have ep := hp.2.2 hy.1
  unfold integrand at ip ep
  simp only [linear] at ip ep
  exact ⟨ip,ep.trans (by ring)⟩

private theorem combination (pq : p < q) (s x : ℝ) :
    let c := (q-s)/(q-p)
    x-s = c*(x-p)+(1-c)*(x-q) := by
  dsimp only
  have := sub_pos.mpr pq
  field_simp
  ring

/-- The two endpoint specializations give the mass and the first moment
without any independent trigonometric substitution. -/
private theorem affine (pq : p < q) (s : ℝ) :
    IntegrableOn (fun x => (x-s) / √((x-p)*(q-x))) (Ioo p q) ∧
    (∫ x in Ioo p q, (x-s) / √((x-p)*(q-x))) / π = (p+q)/2-s := by
  obtain ⟨ip,ep⟩ := endpoint pq (left_mem_Icc.mpr pq.le)
  obtain ⟨iq,eq⟩ := endpoint pq (right_mem_Icc.mpr pq.le)
  let c := (q-s)/(q-p)
  have rep : (fun x => (x-s)/√((x-p)*(q-x))) = fun x =>
      c*((x-p)/√((x-p)*(q-x))) + (1-c)*((x-q)/√((x-p)*(q-x))) := by
    funext x
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, combination pq s x]
  rw [rep]
  have i1 := ip.const_mul c
  have i2 := iq.const_mul (1-c)
  refine ⟨i1.add i2,?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, add_div,
    mul_div_assoc, mul_div_assoc, ep, eq]
  exact Eq.symm (combination pq s ((p+q)/2))

/-- The unnormalized arcsine density has mass π. -/
theorem mass (pq : p < q) : (∫ x in Ioo p q, 1 / √((x-p)*(q-x))) = π := by
  have ha := affine pq 0
  have hb := affine pq 1
  have eq : (fun x => 1 / √((x-p)*(q-x))) =
      fun x => (x-0)/√((x-p)*(q-x)) - (x-1)/√((x-p)*(q-x)) := by
    ext x
    ring
  rw [eq, integral_sub ha.1 hb.1]
  have h0 := (div_eq_iff Real.pi_pos.ne').mp ha.2
  have h1 := (div_eq_iff Real.pi_pos.ne').mp hb.2
  linarith

private theorem radical_upper (lh : l ≤ h) {x : ℝ} (hx : h ≤ x) :
    radical l h x ≤ x-(l+h)/2 := by
  unfold radical
  split_ifs with hh hl
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (l-h)]⟩
  · linarith
  · linarith

private theorem radical_nonpos {x : ℝ} (hx : x ≤ h) :
    radical l h x ≤ 0 := by
  rw [radical, if_neg hx.not_gt]
  split <;> simp [Real.sqrt_nonneg]

private theorem raw_bound (lh : l ≤ h) (pq : p < q) :
    (∫ x in Ioo p q, integrand l h p q x) / π ≤ max ((p+q-l-h)/2) 0 := by
  rcases le_or_gt q h with qh|hq
  · refine le_trans ?_ (le_max_right _ _)
    apply div_nonpos_of_nonpos_of_nonneg _ Real.pi_pos.le
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (radical_nonpos (hx.2.le.trans qh)) (sqrt_nonneg _)
  rcases le_or_gt p h with ph|hp
  · exact (sliced lh ph hq.le pq).2.1.trans (le_max_left _ _)
  have aff := affine pq ((l+h)/2)
  have hi : IntegrableOn (integrand l h p q) (Ioo p q) := by
    refine aff.1.mono' ?_ ?_
    · rw [split_integrand lh]
      exact (plus_meas.sub minus_meas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hh := hp.trans hx.1
    have hn : 0 ≤ integrand l h p q x := by
      rw [integrand, radical, if_pos hh]
      positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right (radical_upper lh hh.le) (sqrt_nonneg _)
  apply le_trans _ (le_max_left _ _)
  rw [show (p+q-l-h)/2 = (p+q)/2 - (l+h)/2 by ring, ← aff.2]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  refine integral_mono_ae hi aff.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact div_le_div_of_nonneg_right (radical_upper lh (hp.trans hx.1).le) (sqrt_nonneg _)

variable {a b s d : ℝ}

/-- The signed radical tests the positive part of the midpoint difference. -/
theorem bound (hb : 0 ≤ b) (hd : 0 ≤ d) : orbit a b s d ≤ max (a-s) 0 := by
  unfold orbit
  split_ifs with h₀
  · rcases le_or_gt a (s+d) with h|h
    · exact (radical_nonpos h).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      convert radical_upper (show s-d ≤ s+d by linarith) h.le using 1
      ring
  · have H := raw_bound (show s-d ≤ s+d by linarith) (show a-b < a+b by have : 0 < b := lt_of_le_of_ne (by linarith) (Ne.symm h₀); linarith)
    rw [show (a-b+(a+b)-(s-d)-(s+d))/2 = a-s by ring] at H
    exact H

/-- A containing orbit realizes the linear part, regardless of its width. -/
theorem outer (hd : 0 ≤ d) (hu : a-b ≤ s-d) (hv : s+d ≤ a+b) :
    orbit a b s d = a-s := by
  unfold orbit
  split_ifs with h₀
  · have h : d = 0 := by linarith
    simp [h,linear]
  · have H := (sliced (show s-d ≤ s+d by linarith) (show a-b ≤ s+d by linarith)
      hv (show a-b < a+b by have : 0 < b := lt_of_le_of_ne (by linarith) (Ne.symm h₀); linarith)).2.2 hu
    rw [show (a-b+(a+b)-(s-d)-(s+d))/2 = a-s by ring] at H
    exact H

/-- An orbit inside the test interval sees zero everywhere. -/
theorem inner (hb : 0 ≤ b) (hu : s-d ≤ a-b) (hv : a+b ≤ s+d) :
    orbit a b s d = 0 := by
  unfold orbit
  split_ifs with h₀
  · rw [radical,if_neg (by linarith),if_neg (by linarith)]
  · have eq : (∫ x in Ioo (a-b) (a+b), radical (s-d) (s+d) x /
        √((x-(a-b))*((a+b)-x))) = ∫ _x in Ioo (a-b) (a+b), (0:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [radical, if_neg ((hx.2.le.trans hv).not_gt), if_neg ((hu.trans hx.1.le).not_gt),
        zero_div]
    rw [eq,integral_zero,zero_div]

variable {k : ℝ}

private def chart (l h k t : ℝ) : ℝ := (l*k^2+h*t^2)/(k^2+t^2)

private def jac (l h k t : ℝ) : ℝ := 2*(h-l)*k^2*t/(k^2+t^2)^2

private lemma chart_deriv (hk : 0 < k) (t : ℝ) :
    HasDerivAt (chart l h k) (jac l h k t) t := by
  have ht := (hasDerivAt_id' t).fun_pow 2
  have hn := (ht.const_mul h).const_add (l*k^2)
  have hd := ht.const_add (k^2)
  convert hn.div hd (by positivity) using 1
  unfold jac
  ring

private lemma chart_mono (lh : l < h) (hk : 0 < k) :
    MonotoneOn (chart l h k) (Ioi 0) := by
  intro x hx y hy xy
  have hp : 0 < x := hx
  have hp' : 0 < y := hy
  rw [chart,chart,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 0 ≤ (h-l)*k^2*(y^2-x^2) := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr lh.le) (sq_nonneg _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hp.le xy _))
  linarith

private lemma chart_image (lh : l < h) (hk : 0 < k) :
    (chart l h k) '' Ioi 0 = Ioo l h := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' : 0 < t := ht
    rw [mem_Ioo,chart,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor
    · linarith [mul_pos (sub_pos.mpr lh) (sq_pos_of_pos ht')]
    · linarith [mul_pos (sub_pos.mpr lh) (sq_pos_of_pos hk)]
  · rintro ⟨hl,hh⟩
    have hp : 0 < h-x := sub_pos.mpr hh
    have hq : 0 < x-l := sub_pos.mpr hl
    have ht : 0 < k^2*(x-l)/(h-x) := by positivity
    refine ⟨√(k^2*(x-l)/(h-x)), Real.sqrt_pos_of_pos ht, ?_⟩
    rw [chart,Real.sq_sqrt ht.le,div_eq_iff (by positivity)]
    field_simp
    ring

private lemma chart_density (lh : l < h) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    √((chart l h k t-l)*(h-chart l h k t)) = (h-l)*k*t/(k^2+t^2) := by
  have ht' := sub_pos.mpr lh
  have hsq : (chart l h k t-l)*(h-chart l h k t) = ((h-l)*k*t/(k^2+t^2))^2 := by
    unfold chart
    field_simp
    ring
  rw [hsq,Real.sqrt_sq (by positivity)]

private lemma chart_cancel (lh : l < h) (hk : 0 < k)
    (sh : 0 < s+h) (scale : (s+l)*k^2 = s+h) {t : ℝ} (ht : 0 < t) :
    jac l h k t * (1/(s+chart l h k t) / √((chart l h k t-l)*(h-chart l h k t))) =
      (2*k/(s+h)) * (1+t^2)⁻¹ := by
  have ht' := sub_pos.mpr lh
  have hshift : s+chart l h k t = ((s+h)*(1+t^2))/(k^2+t^2) := by
    rw [chart]
    field_simp
    linarith
  rw [chart_density lh hk ht, hshift,jac]
  field_simp

/-- Arcsine resolvent on the negative real axis. The positive half-line
parametrizes the entire open interval by a scaled half-angle tangent. -/
theorem resolvent (lh : l < h) (sl : 0 < s+l) :
    (∫ x in Ioo l h, (1/(s+x)) / √((x-l)*(h-x))) = π/√((s+l)*(s+h)) := by
  have sh : 0 < s+h := by linarith
  let k := √((s+l)*(s+h))/(s+l)
  have hk : 0 < k := by unfold k; positivity
  have scale : (s+l)*k^2 = s+h := by
    unfold k
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (chart l h k) (jac l h k t) (Ioi 0) t :=
    fun t _ => (chart_deriv hk t).hasDerivWithinAt
  calc
    _ = ∫ t in Ioi (0:ℝ), (2*k/(s+h)) * (1+t^2)⁻¹ := by
      rw [← chart_image lh hk, integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioi hd (chart_mono lh hk)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact chart_cancel lh hk sh scale ht
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_inv_one_add_sq,Real.arctan_zero, sub_zero]
      unfold k
      field_simp
      exact Real.sq_sqrt (mul_pos sl sh).le

end Puthoff.Hinge

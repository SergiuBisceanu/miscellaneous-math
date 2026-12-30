import Interpolation.Logarithm
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Change of coordinate on the generic fibre

Exponentiation by a p-adic integer on principal units. The estimates are uniform
in the integral exponent, so composition can be checked on the diagonal of the
two approximating sequences.
-/

namespace Interpolation.Action

open Filter Topology IsUltrametricDist Fibres IsLocalRing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {z w : K}

private theorem norm_le (hz : ‖z - 1‖ < 1) : ‖z‖ ≤ 1 := by
  have h := norm_add_le_max (z - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le hz.le le_rfl)

private theorem power_lipschitz (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul, norm_mul, norm_pow]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

private theorem power_bound (hz : ‖z - 1‖ < 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
  simpa only [one_pow] using power_lipschitz (norm_le hz) (by simp : ‖(1 : K)‖ ≤ 1) n

private theorem divisible (hz : ‖z - 1‖ < 1) {m n d : ℕ} (hmn : m ≤ n) (hd : d ∣ n - m) :
    ‖z ^ n - z ^ m‖ ≤ ‖z ^ d - 1‖ := by
  obtain ⟨k, hk⟩ := hd
  have hn : n = m + d * k := by rw [← hk, Nat.add_sub_of_le hmn]
  rw [hn, pow_add, pow_mul, ← mul_sub_one, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le (Kernel.pow_mem hz _))).trans
    (power_bound (Kernel.pow_mem hz d) k)

private theorem congr_bound (hz : ‖z - 1‖ < 1) {m n d : ℕ} (h : m ≡ n [MOD d]) :
    ‖z ^ n - z ^ m‖ ≤ ‖z ^ d - 1‖ := by
  rcases le_total m n with hmn | hnm
  · exact divisible hz hmn ((Nat.modEq_iff_dvd' hmn).mp h)
  · rw [norm_sub_rev]
    exact divisible hz hnm ((Nat.modEq_iff_dvd' hnm).mp h.symm)

/-- The limit along the least nonnegative residues. -/
noncomputable def act (z : K) (a : ℤ_[p]) : K :=
  limUnder atTop (fun n => z ^ a.appr n)

variable [CompleteSpace K]

theorem tendsto_act (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (a : ℤ_[p]) :
    Tendsto (fun n => z ^ a.appr n) atTop (𝓝 (act z a)) := by
  have hs := Kernel.powers_tendsto (Fact.out : p.Prime) hsmall hz
  have hc : CauchySeq (fun n => z ^ a.appr n) := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hs ε hε).exists
    refine ⟨k, fun n hn => ?_⟩
    rw [dist_eq_norm] at hk ⊢
    exact (divisible hz (a.appr_mono hn) (a.dvd_appr_sub_appr k n hn)).trans_lt hk
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  rwa [act, hw.limUnder_eq]

/-- Uniform approximation on each closed subdisc, for every exponent. -/
theorem act_error (hsmall : ‖(p : K)‖ < 1) {r : ℝ} (hr : r < 1) (hz : ‖z - 1‖ ≤ r)
    (a : ℤ_[p]) (n : ℕ) :
    ‖act z a - z ^ a.appr n‖ ≤ (max ‖(p : K)‖ (r ^ (p - 1))) ^ n * r := by
  apply le_of_tendsto (((tendsto_act hsmall (hz.trans_lt hr) a).sub_const (z ^ a.appr n)).norm)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (divisible (hz.trans_lt hr) (a.appr_mono hk) (a.dvd_appr_sub_appr n k hk)).trans
    (Kernel.iterated_bound Fact.out hsmall hr hz n)

theorem act_mem (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (a : ℤ_[p]) :
    ‖act z a - 1‖ < 1 :=
  (le_of_tendsto' (((tendsto_act hsmall hz a).sub_const 1).norm)
    (fun n => power_bound hz (a.appr n))).trans_lt hz

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem same_limit {f g : ℕ → K} {x : K} {r : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n, ‖f n - g n‖ ≤ r n) : Tendsto g atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_dist hf
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) h hr

/-- Any representatives of the successive reductions give the same limit. -/
theorem tendsto_of_residues (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1)
    (a : ℤ_[p]) (u : ℕ → ℕ) (hu : ∀ n, (u n : ZMod (p ^ n)) = PadicInt.toZModPow n a) :
    Tendsto (fun n => z ^ u n) atTop (𝓝 (act z a)) := by
  apply same_limit (tendsto_act hsmall hz a) (tendsto_iff_norm_sub_tendsto_zero.mp
    (Kernel.powers_tendsto (Fact.out : p.Prime) hsmall hz))
  intro n
  exact congr_bound hz ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hu n))

theorem act_mul (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (a b : ℤ_[p]) :
    act (act z a) b = act z (a * b) := by
  have hd := tendsto_of_residues hsmall hz (a * b) (fun n => a.appr n * b.appr n)
    (fun n => by rw [Nat.cast_mul, map_mul]; rfl)
  apply tendsto_nhds_unique (tendsto_act hsmall (act_mem hsmall hz a) b)
  apply same_limit hd (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_act hsmall hz a))
  intro n
  rw [pow_mul]
  exact power_lipschitz (norm_le (Kernel.pow_mem hz _)) (norm_le (act_mem hsmall hz a)) _

theorem act_natCast (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (k : ℕ) :
    act z (k : ℤ_[p]) = z ^ k :=
  tendsto_nhds_unique (tendsto_of_residues hsmall hz (k : ℤ_[p]) (fun _ => k)
    (fun _ => (map_natCast _ _).symm)) tendsto_const_nhds

theorem act_one (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) :
    act z (1 : ℤ_[p]) = z := by
  simpa only [Nat.cast_one, pow_one] using act_natCast hsmall hz 1

theorem act_inverse (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (a : ℤ_[p]ˣ) :
    act (act z a.val) (a⁻¹).val = z := by
  rw [act_mul hsmall hz, a.mul_inv, act_one hsmall hz]

theorem act_add (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (a b : ℤ_[p]) :
    act z (a + b) = act z a * act z b := by
  have hd := tendsto_of_residues hsmall hz (a + b) (fun n => a.appr n + b.appr n)
    (fun n => by rw [Nat.cast_add, map_add]; rfl)
  simp_rw [pow_add] at hd
  exact tendsto_nhds_unique hd ((tendsto_act hsmall hz a).mul (tendsto_act hsmall hz b))

theorem mul_act (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    (a : ℤ_[p]) : act (z * w) a = act z a * act w a := by
  have hd := tendsto_act hsmall (Kernel.mul_mem hz hw) a
  simp_rw [mul_pow] at hd
  exact tendsto_nhds_unique hd ((tendsto_act hsmall hz a).mul (tendsto_act hsmall hw a))

/-- On a finite level the action is exactly reduction of the exponent. -/
theorem act_root (hsmall : ‖(p : K)‖ < 1) {k : ℕ} (htors : z ^ (p ^ k) = 1)
    (a : ℤ_[p]) : act z a = z ^ a.appr k := by
  have hz := Kernel.root_mem (Fact.out : p.Prime) hsmall htors
  apply tendsto_nhds_unique (tendsto_act hsmall hz a)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := divisible hz (a.appr_mono hn) (a.dvd_appr_sub_appr k n hn)
  rw [htors, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h.symm

private theorem tendsto_appr (a : ℤ_[p]) :
    Tendsto (fun n => (a.appr n : ℤ_[p])) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  apply squeeze_zero (fun _ => norm_nonneg _)
    _ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp)
  intro n
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  rw [norm_sub_rev, hc, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

omit [CompleteSpace K] in
private theorem scalar_bound (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p]) :
    ‖ι a‖ ≤ 1 := by
  apply le_of_tendsto' (((hi.tendsto a).comp (tendsto_appr a)).norm)
  intro n
  simp only [Function.comp_apply, map_natCast]
  exact norm_natCast_le_one _ _

section Log

variable [CharZero K]

omit [CompleteSpace K] in
private theorem series_norm (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1)
    (ι : ℤ_[p] →+* K) (hi : Continuous ι) :
    Summable (fun k : ℕ => ‖(-1 : K) ^ (k + 1) * (z - 1) ^ k / (k : K)‖) := by
  have hp := (Fact.out : p.Prime)
  have hpos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨d, hd⟩ := Estimates.loss_bound hp.one_lt (inv_nonneg.mpr hpos.le)
  have hg := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖‖z - 1‖‖ < 1 by simpa using hz)
  apply Summable.of_norm_bounded hg
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hu : IsUnit (Coefficients.freePart p n : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
    exact Coefficients.prime_not_dvd_freePart hp (Nat.pos_of_ne_zero hn)
  obtain ⟨v, hv⟩ := isUnit_iff_dvd_one.mp hu
  have he : (n : K) * ι v = (p : K) ^ padicValNat p n := by
    have hc : (n : ℤ_[p]) = (p : ℤ_[p]) ^ padicValNat p n * Coefficients.freePart p n := by
      exact_mod_cast (Coefficients.freePart_spec p n).symm
    rw [← map_natCast ι, hc, map_mul, map_pow, map_natCast, mul_assoc, ← map_mul, ← hv, map_one,
      mul_one]
  have hne : (n : K)⁻¹ = ι v * ((p : K)⁻¹) ^ padicValNat p n := by
    rw [inv_pow, ← he, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact right_ne_zero_of_mul (he ▸ pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  rw [norm_norm, div_eq_mul_inv, hne, norm_mul, norm_mul, norm_pow (-1 : K), norm_neg,
    norm_one, one_pow, one_mul, norm_pow, norm_mul, norm_pow, norm_inv, mul_comm (‖z - 1‖ ^ n)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_of_le_one_left (by positivity) (scalar_bound ι hi v)).trans ?_
  refine le_trans ?_ (hd n (Nat.pos_of_ne_zero hn))
  apply pow_le_pow_right₀ (one_le_inv₀ hpos |>.mpr hsmall.le)
  exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)

/-- The actual series transforms by the scalar of the exponent. -/
theorem log_act (hsmall : ‖(p : K)‖ < 1)
    (hz : ‖z - 1‖ < 1) (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p]) :
    logSeries (act z a) = ι a * logSeries z := by
  have ha := Product.additive_of_limit Fact.out hsmall fun z hz =>
    Logarithm.limit_of_summable Fact.out hsmall z (series_norm hsmall hz ι hi)
  have hsum := series_norm hsmall hz ι hi
  have hs : Tendsto (fun n => logSeries (z ^ a.appr n)) atTop (𝓝 (logSeries (act z a))) := by
    unfold logSeries
    refine tendsto_tsum_of_dominated_convergence
      (f := fun n (k : ℕ) => (-1 : K) ^ (k + 1) * (z ^ a.appr n - 1) ^ k / (k : K)) hsum ?_ ?_
    · intro k
      exact (tendsto_const_nhds.mul (((tendsto_act hsmall hz a).sub_const 1).pow k)).div_const _
    · refine Eventually.of_forall fun n k => ?_
      rw [norm_div, norm_div, norm_mul, norm_mul, norm_pow (z ^ a.appr n - 1), norm_pow (z - 1)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (power_bound hz _) _) (norm_nonneg _)) (norm_nonneg _)
  apply tendsto_nhds_unique hs
  simp_rw [Kernel.log_pow ha hz]
  simpa only [Function.comp_def, map_natCast] using
    ((hi.tendsto a).comp (tendsto_appr a)).mul_const (logSeries z)

end Log

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem integral_expansion (z : K) (m : ℕ) :
    ∑' k : ℕ, (m.choose k : K) * (z - 1) ^ k = z ^ m := by
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · have e := add_pow (z - 1) (1 : K) m
    simp only [sub_add_cancel, one_pow, mul_one] at e
    rw [e]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

/-- The binomial series represents the action, with geometric majorant
independent of the exponent. -/
theorem binomial_hasSum (hsmall : ‖(p : K)‖ < 1) (hz : ‖z - 1‖ < 1)
    (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p]) :
    HasSum (fun k : ℕ => ι (Ring.choose a k) * (z - 1) ^ k) (act z a) := by
  have hs := summable_geometric_of_lt_one (norm_nonneg _) hz
  have h : Summable (fun k : ℕ => ι (Ring.choose a k) * (z - 1) ^ k) := by
    refine Summable.of_norm_bounded hs fun k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (scalar_bound ι hi _)
  suffices he : act z a = ∑' k : ℕ, ι (Ring.choose a k) * (z - 1) ^ k by
    rw [he]
    exact h.hasSum
  apply tendsto_nhds_unique (tendsto_act hsmall hz a)
  simp_rw [← integral_expansion z]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n k => ((a.appr n).choose k : K) * (z - 1) ^ k) hs ?_ ?_
  · intro k
    have hc := (hi.comp (PadicInt.continuous_choose k)).tendsto a
    simpa only [Function.comp_def, Ring.choose_natCast, map_natCast] using
      (hc.comp (tendsto_appr a)).mul_const ((z - 1) ^ k)
  · refine Eventually.of_forall fun n k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ _)

/-- The transition series for λ' = uλ. -/
noncomputable def coordinate (ι : ℤ_[p] →+* K) (a : ℤ_[p]) (t u x : K) : K :=
  u⁻¹ * ∑' k : ℕ, ι (Ring.choose a (k + 1)) * t ^ k * x ^ (k + 1)

omit [CompleteSpace K] in
/-- Uniform in the exponent, including λ = 0. -/
theorem coordinate_bound (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p])
    (t x : K) (k : ℕ) :
    ‖ι (Ring.choose a (k + 1)) * t ^ k * x ^ (k + 1)‖ ≤ ‖x‖ * ‖t * x‖ ^ k := by
  rw [pow_succ x, ← mul_assoc, mul_assoc (ι _), ← mul_pow, norm_mul, norm_mul,
    norm_pow, mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (scalar_bound ι hi _)) (norm_nonneg _)

theorem coordinate_summable (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p])
    {t x : K} (hx : ‖t * x‖ < 1) :
    Summable (fun k : ℕ => ι (Ring.choose a (k + 1)) * t ^ k * x ^ (k + 1)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left ‖x‖)
    (coordinate_bound ι hi a t x)

/-- Joint continuity, with λ allowed to specialize to zero. -/
theorem tendsto_coordinate (ι : ℤ_[p] →+* K) (hi : Continuous ι)
    {E : Type*} {l : Filter E} {a : ℤ_[p]} {t u x : K} {A : E → ℤ_[p]} {T U X : E → K}
    (ha : Tendsto A l (𝓝 a)) (ht : Tendsto T l (𝓝 t)) (hu : Tendsto U l (𝓝 u))
    (hx : Tendsto X l (𝓝 x)) (hu' : u ≠ 0) (hx' : ‖t * x‖ < 1) :
    Tendsto (fun s => coordinate ι (A s) (T s) (U s) (X s)) l (𝓝 (coordinate ι a t u x)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx'
  have hs := (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) hr').mul_left (‖x‖ + 1)
  unfold coordinate
  refine (hu.inv₀ hu').mul ?_
  refine tendsto_tsum_of_dominated_convergence (f := fun s k =>
    ι (Ring.choose (A s) (k + 1)) * T s ^ k * X s ^ (k + 1)) hs ?_ ?_
  · intro k
    have hc := (hi.comp (PadicInt.continuous_choose (k + 1))).tendsto a
    exact ((hc.comp ha).mul (ht.pow k)).mul (hx.pow (k + 1))
  · filter_upwards [(ht.mul hx).norm.eventually_lt_const hr,
      hx.norm.eventually_lt_const (lt_add_one ‖x‖)] with s htx hxs
    intro k
    exact (coordinate_bound ι hi (A s) _ _ k).trans
      (mul_le_mul hxs.le (pow_le_pow_left₀ (norm_nonneg _) htx.le _) (by positivity)
        (by positivity))

theorem coordinate_act (hsmall : ‖(p : K)‖ < 1) (ι : ℤ_[p] →+* K)
    (hi : Continuous ι) (a : ℤ_[p]) {t u x : K} (hu : u ≠ 0) (hx : ‖t * x‖ < 1) :
    1 + u * t * coordinate ι a t u x = act (1 + t * x) a := by
  have hz : ‖1 + t * x - 1‖ < 1 := by rwa [add_sub_cancel_left]
  have hs := binomial_hasSum hsmall hz ι hi a
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp only [Ring.choose_zero_right, map_one, pow_zero, mul_one, add_sub_cancel_left]
  congr 1
  rw [coordinate, ← mul_assoc, mul_right_comm u t, mul_inv_cancel₀ hu, one_mul, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_pow, pow_succ t]
  ring

/-- At every denominator the original and changed towers give the same label. -/
theorem coordinate_label (hsmall : ‖(p : K)‖ < 1) (ι : ℤ_[p] →+* K)
    (hi : Continuous ι) (a : ℤ_[p]) {t u x ζ : K} (hu : u ≠ 0) {k : ℕ}
    (hζ : ζ ^ (p ^ k) = 1) (i : ℕ) (hx : 1 + t * x = ζ ^ i) :
    1 + u * t * coordinate ι a t u x = (ζ ^ a.appr k) ^ i := by
  have hp : (ζ ^ i) ^ (p ^ k) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]
  have h := Kernel.root_mem Fact.out hsmall hp
  rw [← hx, add_sub_cancel_left] at h
  rw [coordinate_act hsmall ι hi a hu h, hx, act_root hsmall hp,
    ← pow_mul, Nat.mul_comm, pow_mul]

theorem coordinate_comp (hsmall : ‖(p : K)‖ < 1) (ι : ℤ_[p] →+* K)
    (hi : Continuous ι) (a b : ℤ_[p]) {t u v x : K} (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : ‖t * x‖ < 1) :
    coordinate ι b (u * t) v (coordinate ι a t u x) = coordinate ι (a * b) t (v * u) x := by
  have hz : ‖1 + t * x - 1‖ < 1 := by rwa [add_sub_cancel_left]
  have hc := coordinate_act hsmall ι hi a hu hx
  have hy := act_mem hsmall hz a
  rw [← hc, add_sub_cancel_left] at hy
  have hd := coordinate_act hsmall ι hi b hv hy
  rw [hc, act_mul hsmall hz, ← coordinate_act hsmall ι hi (a * b) (mul_ne_zero hv hu) hx,
    ← mul_assoc v u t] at hd
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hv hu) ht) (add_left_cancel hd)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem coordinate_special (ι : ℤ_[p] →+* K) (a : ℤ_[p]) (x : K) (ha : ι a ≠ 0) :
    coordinate ι a 0 (ι a) x = x := by
  rw [coordinate, tsum_eq_single 0]
  · simp [inv_mul_cancel_left₀ ha]
  · intro k hk
    simp [zero_pow hk]

variable [CharZero K] {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
variable [CharP (ResidueField R) p] {t : R}

/-- Equivariance of the normalized logarithm for λ' = uλ. -/
theorem coordinate_L (ht : t ≠ 0) (hroot : (1 + t) ^ p = 1) (f : R →+* K)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hft : f t ≠ 0) (hsmall : ‖(p : K)‖ < 1)
    (ι : ℤ_[p] →+* K) (hi : Continuous ι) (a : ℤ_[p])
    {t' : R} (ht' : t' ≠ 0) (hroot' : (1 + t') ^ p = 1)
    {u x : K} (hu : u ≠ 0) (he : f t' = u * f t) (hx : ‖f t * x‖ < 1) :
    L p f t' (coordinate ι a (f t) u x) = ι a / u * L p f t x := by
  have hz : ‖1 + f t * x - 1‖ < 1 := by rwa [add_sub_cancel_left]
  have hc := coordinate_act hsmall ι hi a hu hx
  rw [← he] at hc
  have hy := act_mem hsmall hz a
  rw [← hc, add_sub_cancel_left] at hy
  have h := log_act hsmall hz ι hi a
  rw [← hc, generic Fact.out ht' hroot' f hf _ hy, generic Fact.out ht hroot f hf _ hx] at h
  apply mul_left_cancel₀ (show -f t' ≠ 0 by rw [he]; exact neg_ne_zero.mpr (mul_ne_zero hu hft))
  rw [h, he]
  field_simp

end Interpolation.Action

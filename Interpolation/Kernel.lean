import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# The kernel on a nonarchimedean field

We isolate the two analytic inputs about a logarithm: its group law on
principal units and injectivity near one. The p-power estimates and the
uniform order bound are independent of these inputs.
-/

namespace Interpolation.Kernel

open IsUltrametricDist Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {p : ℕ} {z : K} {r : ℝ}

private theorem sub_bound (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

/-- The intermediate binomial terms, with a factor p taken out. -/
theorem error_bound (hp : p.Prime) (hz : ‖z - 1‖ ≤ 1) :
    ‖(z ^ p - 1) - (z - 1) ^ p‖ ≤ ‖(p : K)‖ * ‖z - 1‖ := by
  have he := add_pow_prime_eq hp (z - 1) (1 : K)
  simp only [sub_add_cancel, one_pow, mul_one] at he
  rw [he, show ∀ a b : K, a + 1 + b - 1 - a = b by intros; ring, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hmem : (Finset.Ioo 0 p).Nonempty := ⟨1, Finset.mem_Ioo.mpr ⟨by decide, hp.one_lt⟩⟩
  obtain ⟨i, hi, h⟩ := exists_norm_finset_sum_le_of_nonempty hmem
    (fun k => (z - 1) ^ k * ((p.choose k / p : ℕ) : K))
  refine h.trans ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one _ _)).trans
    (pow_le_of_le_one (norm_nonneg _) hz (Finset.mem_Ioo.mp hi).1.ne')

/-- The p-power endomorphism is strictly contracting on every closed
subdisc of the open unit disc about one. -/
theorem contraction (hp : p.Prime) (hz : ‖z - 1‖ ≤ 1) :
    ‖z ^ p - 1‖ ≤ max ‖(p : K)‖ (‖z - 1‖ ^ (p - 1)) * ‖z - 1‖ := by
  have h := norm_add_le_max ((z ^ p - 1) - (z - 1) ^ p) ((z - 1) ^ p)
  rw [sub_add_cancel, norm_pow] at h
  rw [max_mul_of_nonneg _ _ (norm_nonneg _), ← pow_succ, Nat.sub_add_cancel hp.pos]
  exact h.trans (max_le_max (error_bound hp hz) le_rfl)

omit [IsUltrametricDist K] in
private theorem ratio_lt (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hr0 : 0 ≤ r) (hr : r < 1) :
    max ‖(p : K)‖ (r ^ (p - 1)) < 1 :=
  max_lt hsmall (pow_lt_one₀ hr0 hr (Nat.sub_ne_zero_of_lt hp.one_lt))

/-- A common geometric majorant for the entire closed subdisc. -/
theorem iterated_bound (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hr : r < 1) (hz : ‖z - 1‖ ≤ r) (n : ℕ) :
    ‖z ^ (p ^ n) - 1‖ ≤ (max ‖(p : K)‖ (r ^ (p - 1))) ^ n * r := by
  have hr0 := (norm_nonneg _).trans hz
  have hq := ratio_lt hp hsmall hr0 hr
  have hq0 : 0 ≤ max ‖(p : K)‖ (r ^ (p - 1)) := le_max_of_le_left (norm_nonneg _)
  induction n with
  | zero => simpa
  | succ n ih =>
    have hzn := ih.trans (mul_le_of_le_one_left hr0 (pow_le_one₀ hq0 hq.le))
    rw [pow_succ p, pow_mul, pow_succ' (max _ _), mul_assoc]
    refine (contraction hp (hzn.trans hr.le)).trans ?_
    exact mul_le_mul (max_le_max le_rfl (pow_le_pow_left₀ (norm_nonneg _) hzn _)) ih
      (norm_nonneg _) hq0

theorem powers_tendsto (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hz : ‖z - 1‖ < 1) : Tendsto (fun n : ℕ => z ^ (p ^ n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (iterated_bound hp hsmall hz le_rfl)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left (norm_nonneg _))
      (ratio_lt hp hsmall (norm_nonneg _) hz)).mul_const ‖z - 1‖

/-- Uniform entry into an arbitrary smaller ball. -/
theorem uniform_entry (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hr0 : 0 ≤ r) (hr : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ w : K, ‖w - 1‖ ≤ r → ‖w ^ (p ^ n) - 1‖ < δ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left (norm_nonneg _))
    (ratio_lt hp hsmall hr0 hr)).mul_const r
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hδ).exists
  exact ⟨n, fun _ hw => (iterated_bound hp hsmall hr hw n).trans_lt hn⟩

theorem mul_mem {w : K} (hz : ‖z - 1‖ < 1) (hw : ‖w - 1‖ < 1) :
    ‖z * w - 1‖ < 1 := by
  have hw1 : ‖w‖ ≤ 1 := by
    have h := norm_add_le_max (w - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le hw.le le_rfl)
  rw [show z * w - 1 = (z - 1) * w + (w - 1) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_mul]
  exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) hw1).trans_lt hz) hw

theorem pow_mem (hz : ‖z - 1‖ < 1) (n : ℕ) : ‖z ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mul_mem ih hz

/-- All p-power roots of unity belong to the domain of the logarithm. -/
theorem root_mem (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    {n : ℕ} (htors : z ^ (p ^ n) = 1) : ‖z - 1‖ < 1 := by
  have hnorm : ‖z‖ ≤ 1 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h zero_le_one (pow_ne_zero n hp.ne_zero)
    rw [one_pow, ← norm_pow, htors, norm_one] at h'
    exact lt_irrefl _ h'
  have hz : ‖z - 1‖ ≤ 1 := (sub_bound z 1).trans (max_le hnorm (by simp))
  have he := add_pow_prime_pow_eq hp (z - 1) (1 : K) n
  simp only [sub_add_cancel, htors, one_pow, mul_one] at he
  have hsum : ∀ a b : K, 1 = a + 1 + b → a = -b := by
    intro a b h
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = a + 1 + b - 1 := by ring
      _ = 0 := by rw [← h, sub_self]
  have hlt : ‖z - 1‖ ^ (p ^ n) < 1 := by
    rw [← norm_pow, hsum _ _ he, norm_neg, norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) _) hsmall
    obtain ⟨i, _, h⟩ := exists_norm_finset_sum_le (Finset.Ioo 0 (p ^ n))
      (fun k => (z - 1) ^ k * (((p ^ n).choose k / p : ℕ) : K))
    refine h.trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _) (norm_natCast_le_one _ _)
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (pow_ne_zero n hp.ne_zero)).mp
    (by simpa only [one_pow] using hlt)

section Logarithm

variable {L : K → K} {δ : ℝ}

/-- The group law required of a logarithm on the principal units. -/
def AdditiveOnUnits (L : K → K) : Prop :=
  ∀ a b : K, ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → L (a * b) = L a + L b

omit [IsUltrametricDist K] in
theorem log_one (hL : AdditiveOnUnits L) : L 1 = 0 := by
  have h := hL 1 1 (by simp) (by simp)
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero (L 1)).symm)

theorem log_pow (hL : AdditiveOnUnits L) (hz : ‖z - 1‖ < 1) (n : ℕ) :
    L (z ^ n) = (n : K) * L z := by
  induction n with
  | zero => simp [log_one hL]
  | succ n ih =>
    rw [pow_succ, hL _ _ (pow_mem hz n) hz, ih, Nat.cast_succ, add_mul, one_mul]

/-- A single exponent kills every kernel point on the closed subdisc. -/
theorem uniform_kernel (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hL : AdditiveOnUnits L) (hδ : 0 < δ)
    (hinj : Set.InjOn L {w : K | ‖w - 1‖ < δ}) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ n : ℕ, ∀ w : K, ‖w - 1‖ ≤ r → L w = 0 → w ^ (p ^ n) = 1 := by
  obtain ⟨n, hn⟩ := uniform_entry hp hsmall hr0 hr hδ
  refine ⟨n, fun w hw he => hinj (hn w hw) (by simpa using hδ) ?_⟩
  rw [log_pow hL (hw.trans_lt hr), he, mul_zero, log_one hL]

/-- Exact kernel under the logarithm identity and small-ball injectivity. -/
theorem kernel_iff [CharZero K] (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hL : AdditiveOnUnits L) (hδ : 0 < δ)
    (hinj : Set.InjOn L {w : K | ‖w - 1‖ < δ}) :
    (‖z - 1‖ < 1 ∧ L z = 0) ↔ ∃ n : ℕ, z ^ (p ^ n) = 1 := by
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨n, hn⟩ := uniform_kernel hp hsmall hL hδ hinj (norm_nonneg _) hz
    exact ⟨n, hn z le_rfl he⟩
  · rintro ⟨n, hn⟩
    have hz := root_mem hp hsmall hn
    have h := log_pow hL hz (p ^ n)
    rw [hn, log_one hL] at h
    exact ⟨hz, (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr
      (pow_ne_zero n hp.ne_zero))⟩

/-- In the neighborhood of the special fibre, one pth power suffices. -/
theorem first_layer (hp : p.Prime) {t x : K} (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (hram : ‖(p : K)‖ = ‖t‖ ^ (p - 1)) (hL : AdditiveOnUnits L)
    (hinj : Set.InjOn L {w : K | ‖w - 1‖ < ‖t‖})
    (hz : ‖(1 + t * x) - 1‖ < 1) (he : L (1 + t * x) = 0)
    (hx : ‖(p : K)‖ * ‖x‖ ^ p < 1) : (1 + t * x) ^ p = 1 := by
  have hp0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hp_le : ‖(p : K)‖ ≤ ‖t‖ := by
    rw [hram]
    exact pow_le_of_le_one ht.le ht1.le hp0
  have hb : ‖(1 + t * x) ^ p - 1‖ < ‖t‖ := by
    apply (contraction hp hz.le).trans_lt
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), ← pow_succ, Nat.sub_add_cancel hp.pos]
    apply max_lt
    · exact (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right ht hz)
    · rw [add_sub_cancel_left, norm_mul, mul_pow]
      have htp : ‖t‖ ^ p = ‖t‖ * ‖(p : K)‖ := by
        rw [hram, ← pow_succ', Nat.sub_add_cancel hp.pos]
      rw [htp, mul_assoc]
      exact mul_lt_of_lt_one_right ht hx
  apply hinj hb (by simpa using ht)
  rw [log_pow hL hz, he, mul_zero, log_one hL]

/-- Every higher p-power root misses the open ‖p‖ * ‖x‖^p < 1. -/
theorem escape [CharZero K] (hp : p.Prime) {t x : K} (ht : 0 < ‖t‖) (ht1 : ‖t‖ < 1)
    (hram : ‖(p : K)‖ = ‖t‖ ^ (p - 1)) (hL : AdditiveOnUnits L)
    (hinj : Set.InjOn L {w : K | ‖w - 1‖ < ‖t‖}) {n : ℕ}
    (htors : (1 + t * x) ^ (p ^ n) = 1) (hhigher : (1 + t * x) ^ p ≠ 1) :
    1 ≤ ‖(p : K)‖ * ‖x‖ ^ p := by
  have hsmall : ‖(p : K)‖ < 1 := by
    rw [hram]
    exact pow_lt_one₀ ht.le ht1 (Nat.sub_ne_zero_of_lt hp.one_lt)
  obtain ⟨hz, he⟩ := (kernel_iff hp hsmall hL ht hinj).mpr ⟨n, htors⟩
  exact le_of_not_gt fun hx => hhigher (first_layer hp ht ht1 hram hL hinj hz he hx)

end Logarithm

end Interpolation.Kernel

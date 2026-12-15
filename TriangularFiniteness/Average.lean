import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
## Averaging the local count over diagonal units (§4)

The ring-theoretic bounds for individual fibres enter as inequalities.
We sum them and compare with the retained count. The lower estimate is
a supporting-line calculation at the prescribed mean. In the upper
estimate the positive strata are indexed by i, with valuation i+1.
-/

open Finset
noncomputable section
namespace TriangularFiniteness.Average

def retained (M t : ℝ) : ℝ := t * max (t - M) 0 * max (t - 3 * M) 0

/-- It suffices to take the largest allowed excluded class size A/6.
The tangent at A then works uniformly for every smaller M. -/
theorem supporting_line {M A t : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ t) (hm : 6 * M ≤ A) :
    5 / 12 * A ^ 3 + 7 / 4 * A ^ 2 * (t - A) ≤ retained M t := by
  unfold retained
  by_cases h : A / 2 ≤ t
  · have h₁ : 0 ≤ t - A / 6 := by linarith
    have h₂ : 0 ≤ t - A / 2 := by linarith
    calc
      _ ≤ t * (t - A / 6) * (t - A / 2) := by
        linarith only [mul_nonneg (sq_nonneg (t - A)) (show 0 ≤ t + 4 / 3 * A by positivity)]
      _ ≤ _ := by
        gcongr
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_left (by linarith)
  · have h₀ : 0 ≤ t * max (t - M) 0 * max (t - 3 * M) 0 := by positivity
    refine le_trans ?_ h₀
    linarith only [mul_nonneg (sq_nonneg A) (show 0 ≤ 16 * A - 21 * t by linarith)]

theorem mean_lower {I : Type*} [Fintype I] {M A : ℝ} (t : I → ℝ)
    (ha : 0 ≤ A) (hm : 6 * M ≤ A) (ht : ∀ i, 0 ≤ t i)
    (hav : Fintype.card I * A ≤ ∑ i, t i) :
    Fintype.card I * (5 / 12 * A ^ 3) ≤ ∑ i, retained M (t i) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => supporting_line ha (ht i) hm)
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_sub_distrib] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr hav))).trans hs

/-- The factor 7/2 bounds the sum relative to its last term, uniformly
for all residue sizes. This uses only 7/5 ≤ √2. -/
theorem geometric {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ i ∈ range n, (Real.sqrt q) ^ (i + 1) ≤ 7 / 2 * (Real.sqrt q) ^ n := by
  have hs : 7 / 5 ≤ Real.sqrt q := by
    nlinarith [Real.sqrt_nonneg q, Real.sq_sqrt (show 0 ≤ q by linarith)]
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left hs
      (pow_nonneg (Real.sqrt_nonneg q) n)]

/-- Estimate for a single positive valuation after including the
restriction on the number of possible units. -/
private theorem positive_stratum {q U c a : ℝ} {h l τ : ℕ} (hq : 2 ≤ q)
    (hu : c * (Real.sqrt q) ^ τ ≤ 4 * U)
    (ha : a ≤ c * (2 * q ^ (7 * h + τ + l))) :
    a ≤ 8 * U * q ^ (7 * h + l) * (Real.sqrt q) ^ τ := by
  have hq' : 0 ≤ q := by linarith
  calc
    _ ≤ _ := ha
    _ = c * (Real.sqrt q) ^ τ * (2 * q ^ (7 * h + l) * (Real.sqrt q) ^ τ) := by
      have hh : q ^ τ = (Real.sqrt q) ^ τ * (Real.sqrt q) ^ τ := by
        rw [← sq, ← pow_mul, mul_comm τ, pow_mul, Real.sq_sqrt hq']
      rw [pow_add, pow_add, hh, pow_add]
      ring
    _ ≤ 4 * U * (2 * q ^ (7 * h + l) * (Real.sqrt q) ^ τ) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

/-- The zeroth stratum and all positive strata for a fixed product F.
Here l is k−1. The factor 30 includes the contribution at zero. -/
theorem fibre_upper {q U z : ℝ} {h l : ℕ} (hq : 2 ≤ q) (hU : 0 ≤ U)
    (c a : ℕ → ℝ)
    (hz : z ≤ 2 * U * q ^ (7 * h + 2 * l))
    (hu : ∀ i < 2 * l, c i * (Real.sqrt q) ^ (i + 1) ≤ 4 * U)
    (ha : ∀ i < 2 * l, a i ≤ c i * (2 * q ^ (7 * h + (i + 1) + l))) :
    z + ∑ i ∈ range (2 * l), a i ≤ 30 * U * q ^ (7 * h + 2 * l) := by
  have hq' : 0 ≤ q := by linarith
  have hh := Finset.sum_le_sum (s := range (2 * l)) fun i hi =>
    positive_stratum hq (hu i (mem_range.mp hi)) (ha i (mem_range.mp hi))
  rw [← mul_sum] at hh
  have hs := hh.trans (mul_le_mul_of_nonneg_left (geometric hq (2 * l)) (by positivity))
  rw [pow_mul, Real.sq_sqrt hq', pow_add] at hs
  rw [pow_add, show q ^ (2 * l) = q ^ l * q ^ l by rw [two_mul, pow_add]] at hz ⊢
  linarith only [hz, hs]

/-- Cancel the size of the unit group and the cube of the ring size.
Here P = q^(7h), L = q^(k−1), Q = q^e. -/
theorem comparison {U Q P L η δ m : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hP : 0 ≤ P)
    (hL : 0 ≤ L) (heta : 0 < η) (hd : δ = 3 * η) (hk : η * L ≤ 6)
    (hc : m * (U * (5 / 12 * (η * Q) ^ 3)) ≤ Q ^ 3 * (30 * U * (P * (L * L)))) :
    m * δ ^ 5 ≤ 629856 * P := by
  have h₁ : m * η ^ 3 ≤ 72 * P * L ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < U * Q ^ 3 by positivity)
    linarith only [hc]
  have h₂ : (η * L) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg η),
    mul_le_mul_of_nonneg_left h₂ hP]

/-- The nontrivial range of the local counting lemma. The unit index is
I and the product matrix index is J. The number of retained triples at
each unit is bounded below by the elementary exclusion count. At each
matrix z counts valuation zero and a counts the successive positive
strata. The partition inequality permits overcounting on the right. -/
theorem aggregate {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {q η δ m : ℝ} {e h l : ℕ} (hq : 2 ≤ q) (heta : 0 < η) (hd : δ = 3 * η)
    (hm : 0 ≤ m) (hle : l + 1 ≤ e)
    (hk : η * q ^ l < 6) (hk' : 6 ≤ η * q ^ (l + 1))
    (t r : I → ℝ) (z : J → ℝ) (c a : J → ℕ → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hav : Fintype.card I * (η * q ^ e) ≤ ∑ i, t i)
    (hr : ∀ i, retained (q ^ (e - (l + 1))) (t i) ≤ r i)
    (hz : ∀ j, z j ≤ 2 * Fintype.card I * q ^ (7 * h + 2 * l))
    (hu : ∀ j i, i < 2 * l → c j i * (Real.sqrt q) ^ (i + 1) ≤ 4 * Fintype.card I)
    (ha : ∀ j i, i < 2 * l → a j i ≤ c j i * (2 * q ^ (7 * h + (i + 1) + l)))
    (partition : ∑ i, r i ≤ ∑ j, (z j + ∑ i ∈ range (2 * l), a j i))
    (coset : m * Fintype.card J ≤ q ^ (3 * e)) :
    m * δ ^ 5 ≤ 629856 * q ^ (7 * h) := by
  have hq' : 0 < q := by linarith
  have hU : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : 6 * q ^ (e - (l + 1)) ≤ η * q ^ e := by
    have hh := mul_le_mul_of_nonneg_right hk' (pow_nonneg hq'.le (e - (l+1)))
    rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hle] at hh
  have hlo := (mean_lower t (by positivity) hM ht hav).trans
    (Finset.sum_le_sum (fun i _ => hr i))
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    fibre_upper hq hU.le (c j) (a j) (hz j) (hu j) (ha j)
  rw [sum_const, card_univ, nsmul_eq_mul] at hhi
  have hcomb := mul_le_mul_of_nonneg_left (hlo.trans (partition.trans hhi)) hm
  rw [← mul_assoc m (Fintype.card J : ℝ), pow_add q (7*h),
    show q ^ (2 * l) = q ^ l * q ^ l by rw [two_mul, pow_add]] at hcomb
  have hcos : m * Fintype.card J ≤ (q ^ e) ^ 3 := by
    rwa [← pow_mul, mul_comm e]
  refine comparison hU (by positivity : 0 < q ^ e) (by positivity)
    (by positivity) heta hd hk.le ?_
  exact hcomb.trans (mul_le_mul_of_nonneg_right hcos (by positivity))

/-- If at most two classes modulo the indicated power of the uniformizer
are allowed, the square-root saving used in the aggregate bound follows.
The hypothesis on U is the elementary bound for the number of units. -/
theorem unit_saving {q U c : ℝ} {e τ : ℕ} (hq : 2 ≤ q) (hτ : τ ≤ e)
    (hU : q ^ e ≤ 2 * U) (hc : c ≤ 2 * q ^ (e - (τ + 1) / 2)) :
    c * (Real.sqrt q) ^ τ ≤ 4 * U := by
  have hq' : 0 ≤ q := by linarith
  have hs : 1 ≤ Real.sqrt q := by
    nlinarith [Real.sqrt_nonneg q, Real.sq_sqrt hq']
  have hh : (Real.sqrt q) ^ τ ≤ q ^ ((τ + 1) / 2) := by
    have := pow_le_pow_right₀ hs (show τ ≤ 2 * ((τ + 1) / 2) by omega)
    rwa [pow_mul, Real.sq_sqrt hq'] at this
  calc
    _ ≤ 2 * q ^ (e - (τ + 1) / 2) * q ^ ((τ + 1) / 2) :=
      mul_le_mul hc hh (by positivity) (by positivity)
    _ = 2 * q ^ e := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by linarith only [hU]

/-- The excluded cases h = e or k > e use only the ambient size bound. -/
theorem trivial_range {q δ m : ℝ} {e h : ℕ} (hq : 2 ≤ q)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hm : m ≤ q ^ (3 * e))
    (hr : h = e ∨ δ / 3 * q ^ e < 6) :
    m * δ ^ 5 ≤ 629856 * q ^ (7 * h) := by
  have hq' : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have hp := one_le_pow₀ (n := 7 * h) hq'
  have he := mul_le_mul_of_nonneg_right hm (pow_nonneg hd.le 5)
  refine he.trans ?_
  rcases hr with rfl | hl
  · have h₁ := pow_le_pow_left₀ hd.le hd' 5
    rw [one_pow] at h₁
    have h₂ := pow_le_pow_right₀ hq' (show 3 * h ≤ 7 * h by omega)
    exact (mul_le_of_le_one_right (by positivity) h₁).trans (h₂.trans (by linarith only [hp]))
  · have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ δ * q ^ e)
      (show δ * q ^ e ≤ 18 by linarith only [hl]) 3
    have h₂ := pow_le_pow_of_le_one hd.le hd' (show 3 ≤ 5 by decide)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hq₀.le (3 * e))
    rw [mul_comm 3 e, pow_mul] at h₃ ⊢
    linarith only [h₁, h₃, hp]

end TriangularFiniteness.Average

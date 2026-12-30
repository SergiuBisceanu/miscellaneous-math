import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A single coordinate for a tower of roots

On fields the first unequal digit dominates every later digit. We
only need the lower bound |p|, so the proof also works for arbitrary
compatible towers of roots whose terms have norm one.
-/

open IsUltrametricDist

namespace Interpolation.Coordinate

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {p : ℕ} {x y : K}

/-- Two distinct unit roots of the same p-th power are separated by |p|. -/
theorem separation (hp : 0 < p) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (e : x ^ p = y ^ p) (ne : x ≠ y) : ‖(p : K)‖ ≤ ‖x - y‖ := by
  let z := x / y
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hz : ‖z‖ = 1 := by rw [show z = x / y from rfl, norm_div, hx, hy, div_one]
  have hzp : z ^ p = 1 := by
    rw [show z = x / y from rfl, div_pow, e, div_self (pow_ne_zero p hn)]
  have he : z ≠ 1 := fun h => ne ((div_eq_one_iff_eq hn).mp h)
  have hsum : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
    rw [geom_sum_mul, hzp, sub_self]
  have hd : ∑ i ∈ Finset.range p, (z ^ i - 1) = -(p : K) := by
    simp [Finset.sum_sub_distrib, hsum]
  obtain ⟨i, _, hi⟩ := exists_norm_finset_sum_le_of_nonempty
    (show (Finset.range p).Nonempty from ⟨0, Finset.mem_range.mpr hp⟩) (fun j => z ^ j - 1)
  have hdist : ‖z - 1‖ = ‖x - y‖ := by
    dsimp [z]
    rw [div_sub_one hn, norm_div, hy, div_one]
  rw [hd, norm_neg, ← geom_sum_mul, norm_mul, hdist] at hi
  refine hi.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  by_cases h : i = 0
  · simp [h]
  obtain ⟨j, _, hj⟩ := exists_norm_finset_sum_le_of_nonempty
    (show (Finset.range i).Nonempty from ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h)⟩) (fun j => z ^ j)
  exact hj.trans (by simp [hz])

/-- The first coordinate of the input sequence is the first digit. -/
noncomputable def code (p : ℕ) (u : ℕ → K) : K :=
  ∑' n : ℕ, ((p : K) ^ 2) ^ n * u n

variable {u v : ℕ → K}

theorem bound (hs : ‖(p : K)‖ < 1) (h : ∀ i, ‖u i‖ = 1) :
    ‖code p u‖ ≤ 1 := by
  apply norm_tsum_le_of_forall_le
  intro i
  rw [norm_mul, h, mul_one, norm_pow, norm_pow]
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hs.le)

variable [CompleteSpace K]

omit [IsUltrametricDist K] in
theorem expansion (hs : ‖(p : K)‖ < 1) (h : ∀ i, ‖u i‖ = 1) :
    code p u = u 0 + (p : K) ^ 2 * code p (fun n => u (n + 1)) := by
  have ht : Summable (fun n : ℕ => ((p : K) ^ 2) ^ n * u n) :=
    .of_norm_bounded (summable_geometric_of_lt_one (sq_nonneg ‖(p : K)‖)
      (pow_lt_one₀ (norm_nonneg _) hs (by decide : 2 ≠ 0))) (fun i => by
        simp only [norm_mul, norm_pow, h, mul_one, le_refl])
  unfold code
  rw [ht.tsum_eq_zero_add, pow_zero, one_mul, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [pow_succ', mul_assoc]

theorem digit (hp : 0 < p) (hs : ‖(p : K)‖ < 1) (hu : ∀ i, ‖u i‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (prev : u 0 ^ p = v 0 ^ p)
    (hc : code p u = code p v) : u 0 = v 0 := by
  rw [expansion hs hu, expansion hs hv] at hc
  let a := code p (fun i => u (i + 1))
  let b := code p (fun i => v (i + 1))
  have hd : u 0 - v 0 = (p : K) ^ 2 * (b - a) := by
    rw [mul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm _ (v 0)]
    exact hc
  by_contra he
  have hl := separation hp (hu 0) (hv 0) prev he
  have h : ‖b - a‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (bound hs (fun j => hv (j+1))) (bound hs (fun j => hu (j+1)))
  rw [hd, norm_mul, norm_pow] at hl
  have hpos : 0 < ‖(p : K)‖ := by
    by_contra! hle
    have hz := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    exact he (sub_eq_zero.mp (by rw [hd, hz, zero_pow (by decide : 2 ≠ 0), zero_mul]))
  apply (lt_irrefl ‖(p : K)‖)
  exact hl.trans_lt ((mul_le_of_le_one_right (sq_nonneg _) h).trans_lt
    (by rw [sq]; exact mul_lt_of_lt_one_right hpos hs))

/-- The cyclotomic coordinate. Both towers start at a p-th root of unity. -/
theorem injective (hp : 0 < p) (hne : (p : K) ≠ 0) (hs : ‖(p : K)‖ < 1)
    (u₀ : u 0 ^ p = 1) (v₀ : v 0 ^ p = 1)
    (hu : ∀ i, u (i + 1) ^ p = u i) (hv : ∀ i, v (i + 1) ^ p = v i)
    (hc : (p : K) ^ 2 * code p u = (p : K) ^ 2 * code p v) : u = v := by
  have norms (w : ℕ → K) (first : w 0 ^ p = 1) (step : ∀ i, w (i + 1) ^ p = w i) :
      ∀ i, ‖w i‖ = 1 := by
    intro i
    induction i with
    | zero =>
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp
      rw [← norm_pow, first, norm_one, one_pow]
    | succ i ih =>
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp
      rw [← norm_pow, step, ih, one_pow]
  have a := norms u u₀ hu
  have b := norms v v₀ hv
  have all (i : ℕ) :
      u i ^ p = v i ^ p ∧ code p (fun n => u (i+n)) = code p (fun n => v (i+n)) := by
    induction i with
    | zero => exact ⟨u₀.trans v₀.symm, by simpa using mul_left_cancel₀ (pow_ne_zero 2 hne) hc⟩
    | succ i ih =>
      have e := digit hp hs (fun n => a (i+n)) (fun n => b (i+n)) ih.1 ih.2
      refine ⟨(hu i).trans (e.trans (hv i).symm), ?_⟩
      have h := ih.2
      rw [expansion hs (fun n => a (i+n)), expansion hs (fun n => b (i+n)), e] at h
      simpa only [Nat.succ_add, Nat.add_succ] using
        mul_left_cancel₀ (pow_ne_zero 2 hne) (add_left_cancel h)
  funext i
  exact digit hp hs (fun n => a (i+n)) (fun n => b (i+n)) (all i).1 (all i).2

end Interpolation.Coordinate

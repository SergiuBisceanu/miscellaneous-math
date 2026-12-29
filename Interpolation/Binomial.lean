import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! Binomial coefficients in the approximation of the logarithm by p-power maps. -/

namespace Interpolation.Binomial

open Filter Topology

/-- An integral identity valid also for indices beyond the degree. -/
theorem choose_succ {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    (m + 1) * ((p ^ n).choose (m + 1)) = p ^ n * ((p ^ n - 1).choose m) := by
  have h := (Nat.succ_mul_choose_eq (p ^ n - 1) m).symm
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)] at h
  exact (Nat.mul_comm _ _).trans h

/-- For each fixed m, the m-th binomial coefficient of p^n − 1 tends to
the m-th coefficient of the binomial series with exponent −1. -/
theorem choose_limit {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1) (m : ℕ) :
    Tendsto (fun n : ℕ => (((p ^ n - 1).choose m : ℕ) : K)) atTop (𝓝 ((-1 : K) ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall
    have hdiv := ((hpow.mul ih).div_const ((m + 1 : ℕ) : K)).sub ih
    rw [zero_mul, zero_div, zero_sub, ← neg_one_mul, ← pow_succ'] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun n => ?_)
    have hcast : ((m + 1 : ℕ) : K) * ((p ^ n).choose (m + 1) : K) =
        (p : K) ^ n * ((p ^ n - 1).choose m : K) := by
      exact_mod_cast choose_succ hp n m
    have hpascal := Nat.choose_succ_succ' (p ^ n - 1) m
    rw [Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)] at hpascal
    have hn : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    dsimp only
    rw [← hcast, mul_div_cancel_left₀ _ hn, hpascal, Nat.cast_add, add_sub_cancel_left]

end Interpolation.Binomial

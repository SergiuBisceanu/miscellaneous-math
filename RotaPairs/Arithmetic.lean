import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

/-!
The arithmetic of the three signed pair counts in dimension `p + 1`.
All cancellation of powers of `p` takes place over the integers.
-/

namespace RotaPairs

private theorem pair_factorial {n p : ℕ} (hp : p.Prime) (hn : n = p + 1) :
    (n.factorial : ℤ) = n * (p : ℤ) * (p - 1).factorial := by
  have hf : p.factorial = p * (p - 1).factorial := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le] using
      Nat.factorial_succ (p - 1)
  rw [hn, Nat.factorial_succ, hf, Nat.cast_mul, Nat.cast_mul, mul_assoc]

/-- Wilson's congruence, transported to a field of characteristic `p`. -/
private theorem pair_wilson (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) : ((p - 1).factorial : K) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [map_natCast, map_neg, map_one] using
    congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.wilsons_lemma p)

/-- Reduce the signed counts for intersections of size two, one and zero
using Drisko's congruence and the three integer counting identities. -/
theorem pair_weights_mod (K : Type*) [Field K] {p n : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (hn : n = p + 1)
    {A ε t W₂ W₁ W₀ : ℤ}
    (hA : A = ε * p ^ 2 + p ^ 3 * t)
    (h₂ : W₂ * n * p * n.factorial = 2 * A)
    (h₁ : W₁ * n * p * n.factorial = A)
    (h₀ : W₀ * n * ((p : ℤ) - 2) * n.factorial = 2 * A) :
    (W₂ : K) = -2 * (ε : K) ∧ (W₁ : K) = -(ε : K) ∧ (W₀ : K) = 0 := by
  have hpZ : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  have hnK : (n : K) = 1 := by simp [hn]
  have hw := pair_wilson K hp
  have htwo : (2 : K) ≠ 0 := by
    have h := mt (CharP.cast_eq_zero_iff K p 2).mp (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 2) hp2)
    simpa using h
  have hfac := pair_factorial hp hn
  have reduce (w b : ℤ) (h : w * n * p * n.factorial = b * A) :
      (w : K) = -(b : K) * (ε : K) := by
    have hz : w * n ^ 2 * (p - 1).factorial = b * (ε + p * t) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hpZ)
      rw [hfac, hA] at h
      calc
        _ = w * n * p * (n * (p : ℤ) * (p - 1).factorial) := by ring
        _ = b * (ε * p ^ 2 + p ^ 3 * t) := h
        _ = _ := by ring
    have hk := congrArg (Int.cast : ℤ → K) hz
    push_cast at hk
    simpa [hnK, hpK, hw, neg_eq_iff_eq_neg] using hk
  have hzero : W₀ * n ^ 2 * ((p : ℤ) - 2) * (p - 1).factorial =
      2 * (p : ℤ) * (ε + p * t) := by
    apply mul_right_cancel₀ hpZ
    rw [hfac, hA] at h₀
    calc
      _ = W₀ * n * ((p : ℤ) - 2) * (n * (p : ℤ) * (p - 1).factorial) := by ring
      _ = 2 * (ε * p ^ 2 + p ^ 3 * t) := h₀
      _ = _ := by ring
  have hk := congrArg (Int.cast : ℤ → K) hzero
  push_cast at hk
  exact ⟨by simpa using reduce W₂ 2 h₂, by simpa using reduce W₁ 1 (by simpa using h₁),
    by simpa [hnK, hpK, hw, htwo] using hk⟩

end RotaPairs

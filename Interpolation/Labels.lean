import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The inverse Kummer tower. At denominator p^m the label is a p-adic
integer a, representing a / p^m. Its i-th component uses a modulo p^(i+m). -/

namespace Interpolation.Labels

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {ζ : ℕ → R} (prim : ∀ i, IsPrimitiveRoot (ζ i) (p ^ i))
  (step : ∀ i, ζ (i + 1) ^ p = ζ i)

include prim in
/-- Knowing the values at any tail of the primitive levels determines the scalar. -/
theorem detect (m : ℕ) {a b : ℤ_[p]}
    (h : ∀ i, ζ (i + m) ^ (a.toZModPow (i + m)).val =
      ζ (i + m) ^ (b.toZModPow (i + m)).val) : a = b := by
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  have he : a.toZModPow (i + m) = b.toZModPow (i + m) :=
    ZMod.val_injective _ ((prim _).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h i))
  rw [← PadicInt.cast_toZModPow i (i + m) (Nat.le_add_right i m) a,
      ← PadicInt.cast_toZModPow i (i + m) (Nat.le_add_right i m) b, he]

include prim step in
/-- Replacing a / p^i by pa / p^(i+1) leaves its value unchanged. -/
theorem refine_denominator (i : ℕ) (a : ℤ_[p]) :
    ζ (i + 1) ^ (PadicInt.toZModPow (i + 1) ((p : ℤ_[p]) * a)).val =
      ζ i ^ (a.toZModPow i).val := by
  let b := (a.toZModPow (i + 1)).val
  have hb : (b : ZMod (p ^ i)) = a.toZModPow i := by
    rw [← PadicInt.cast_toZModPow i (i + 1) i.le_succ a]
    exact ZMod.natCast_val (a.toZModPow (i + 1))
  have hpow (j n : ℕ) : ζ j ^ (n : ZMod (p ^ j)).val = ζ j ^ n := by
    rw [ZMod.val_natCast, (prim j).eq_orderOf, pow_mod_orderOf]
  have hb' : (b : ZMod (p ^ (i + 1))) = a.toZModPow (i + 1) :=
    ZMod.natCast_zmod_val _
  rw [map_mul, map_natCast, ← hb', ← Nat.cast_mul, hpow, pow_mul, step, ← hb, hpow]

variable [IsDomain R]

include prim step in
/-- Every compatible tower above a root of p-power order has a unique numerator
in the fixed denominator. This includes the integral kernel when m = 0. -/
theorem unique_numerator (m : ℕ) (u : ℕ → R) (hu : ∀ i, u (i + 1) ^ p = u i)
    (h₀ : u 0 ^ (p ^ m) = 1) :
    ∃! a : ℤ_[p], ∀ i, ζ (i + m) ^ (a.toZModPow (i + m)).val = u i := by
  suffices ∃ a : ℤ_[p], ∀ i, ζ (i + m) ^ (a.toZModPow (i + m)).val = u i by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha, fun _ hb ↦ detect prim m fun i ↦ (hb i).trans (ha i).symm⟩
  induction m generalizing u with
  | succ m ih =>
    let v : ℕ → R := fun n ↦ Nat.casesOn (motive := fun _ ↦ R) n (u 0 ^ p) u
    have hv : ∀ i, v (i + 1) ^ p = v i := by
      intro i
      cases i with
      | zero => rfl
      | succ i => exact hu i
    have hv₀ : v 0 ^ (p ^ m) = 1 := by
      change (u 0 ^ p) ^ (p ^ m) = 1
      rw [← pow_mul, ← pow_succ', h₀]
    obtain ⟨a, ha⟩ := ih v hv hv₀
    refine ⟨a, fun i ↦ ?_⟩
    rw [show i + (m + 1) = i + 1 + m by omega]
    exact ha (i + 1)
  | zero =>
    have hpow : ∀ i, u i ^ (p ^ i) = 1 := by
      intro i
      induction i with
      | zero => exact h₀
      | succ i hi => rw [pow_succ', pow_mul, hu, hi]
    choose b hb hbu using fun i ↦ (prim i).eq_pow_of_pow_eq_one (hpow i)
    let f : ℕ → ℤ := fun i ↦ b i
    have hc : ∀ i, (p : ℤ) ^ i ∣ f (i + 1) - f i := by
      intro i
      have he : ζ i ^ b (i + 1) = ζ i ^ b i := by
        rw [← step i, ← pow_mul, Nat.mul_comm p, pow_mul, hbu, hu, step, hbu]
      have hfin : IsOfFinOrder (ζ i) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ i, NeZero.pos _, (prim i).pow_eq_one⟩
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      simp only [f, Int.cast_natCast, ZMod.natCast_eq_natCast_iff, (prim i).eq_orderOf]
      exact hfin.pow_eq_pow_iff_modEq.mp he
    refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hc), ?_⟩
    intro i
    rw [Nat.add_zero, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hc]
    simp only [f, Int.cast_natCast, ZMod.val_natCast_of_lt (hb i), hbu]

end Interpolation.Labels

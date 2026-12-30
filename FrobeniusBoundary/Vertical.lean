import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.Abel

/-!
# Reduction of a Frobenius equation at the vertical divisor

The first calculation is on Witt vectors. The second takes place in
abelian groups, with the surjectivity of the integral difference operator
at a test where all the required solutions have been taken. A is the
regular group, B the outer group and T the truncated group.
-/

namespace FrobeniusBoundary

namespace Vertical

open WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

theorem truncate_kernel (x : WittVector p R) (n : ℕ) :
    truncate n x = 0 ↔ ∃ y : WittVector p R, x = (p ^ n : ℕ) • y := by
  rw [← RingHom.mem_ker, mem_ker_truncate, ← mem_span_p_pow_iff_le_coeff_eq_zero,
    Ideal.mem_span_singleton]
  simp only [dvd_def, nsmul_eq_mul, Nat.cast_pow]

/-- At the next level the representative is multiplied by p. -/
theorem transition {x a : WittVector p R} (n : ℕ)
    (hx : truncate n (WittVector.frobenius x - x) = truncate n a) :
    truncate (n + 1) (WittVector.frobenius ((p : WittVector p R) * x) - (p : WittVector p R) * x) =
    truncate (n + 1) ((p : WittVector p R) * a) := by
  rw [← sub_eq_zero, ← map_sub, truncate_kernel] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, ?_⟩
  rw [map_mul, map_natCast, ← mul_sub, ← mul_sub, hy, pow_succ', mul_smul,
    ← nsmul_eq_mul]

omit [PerfectRing R p] in
/-- The first coordinate has the classical Artin--Schreier sign. -/
theorem first_coordinate (x : WittVector p R) :
    (WittVector.frobenius x - x).coeff 0 = (x.coeff 0) ^ p - x.coeff 0 := by
  change constantCoeff (WittVector.frobenius x - x) = _
  rw [map_sub]
  change (WittVector.frobenius x).coeff 0 - x.coeff 0 = _
  rw [coeff_frobenius_charP]

end Vertical

variable {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]

/-- Reduction modulo q and the two difference operators. -/
structure Reduction (A B T : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    (q : ℕ) where
  d : A →+ A
  D : B →+ B
  i : A →+ B
  trunc : A →+ T
  comm : ∀ a, D (i a) = i (d a)
  onto : Function.Surjective trunc
  modq : ∀ x, trunc x = 0 ↔ ∃ y, x = q • y
  inj : Function.Injective i
  div : Function.Bijective (fun b : B => q • b)

namespace Reduction

variable {q : ℕ} (X : Reduction A B T q)

/-- A finite solution can be represented by an exact integral solution.
In applications the integral equation is solvable locally. -/
theorem exact_representative (hs : Function.Surjective X.d) (a b : A)
    (hb : X.trunc (X.d b) = X.trunc a) :
    ∃ c, X.d c = a ∧ X.trunc c = X.trunc b := by
  obtain ⟨y, hy⟩ := (X.modq (X.d b - a)).mp (by rw [map_sub, hb, sub_self])
  obtain ⟨u, rfl⟩ := hs y
  refine ⟨b - q • u, ?_, ?_⟩
  · rw [map_sub, map_nsmul, ← hy, sub_sub_cancel]
  · rw [map_sub, (X.modq _).mpr ⟨u, rfl⟩, sub_zero]

/-- The divided lift g solves the outer equation with right side a/q. -/
theorem divided_lift {a b : A} (hb : X.d b = a) {f : B} (hf : q • f = X.i a) :
    ∃ g, q • g = X.i b ∧ X.D g = f := by
  obtain ⟨g, hg⟩ := X.div.surjective (X.i b)
  change q • g = X.i b at hg
  refine ⟨g, hg, X.div.injective ?_⟩
  change q • X.D g = q • f
  rw [← map_nsmul, hg, X.comm, hb, hf]

/-- Two divided lifts give the same outer class modulo integral constants
precisely when their numerators agree at the finite level. -/
theorem same_class {a b c : A} (hb : X.d b = a) (hc : X.d c = a)
    {g h : B} (hg : q • g = X.i b) (hh : q • h = X.i c) :
    (∃ z, X.d z = 0 ∧ g - h = X.i z) ↔ X.trunc b = X.trunc c := by
  have he : q • (g - h) = X.i (b - c) := by rw [smul_sub, hg, hh, map_sub]
  rw [← sub_eq_zero, ← map_sub, X.modq]
  constructor
  · rintro ⟨z, _, h⟩
    exact ⟨z, X.inj (by rw [← he, h, map_nsmul])⟩
  · rintro ⟨z, hz⟩
    have hz' : g - h = X.i z := X.div.injective (by
      rw [he, hz, map_nsmul])
    refine ⟨z, X.inj (X.div.injective ?_), hz'⟩
    change q • X.i (X.d z) = q • X.i 0
    rw [← map_nsmul, ← map_nsmul, ← hz, map_sub, hb, hc, sub_self, map_zero, smul_zero]

/-- Extending the finite torsor by the outer constants exhausts the fibre. -/
theorem saturation (hs : Function.Surjective X.d) {a : A} {f g : B}
    (hf : q • f = X.i a) (hg : X.D g = f) :
    ∃ (b : A) (z : B), X.d b = a ∧ X.D z = 0 ∧ q • (g - z) = X.i b := by
  obtain ⟨b, hb⟩ := hs a
  obtain ⟨h, hh, hD⟩ := X.divided_lift hb hf
  exact ⟨b, g - h, hb, by rw [map_sub, hg, hD, sub_self], by rwa [sub_sub_cancel]⟩

end Reduction
end FrobeniusBoundary

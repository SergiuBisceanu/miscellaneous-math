import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The scalar of the comparison

The first calculation is valid in arbitrary modules over a commutative
ring. The second uses the lattice ℤₚ ⊂ ℚₚ. The six operations supply
the diagrams and the kernel hypothesis in the application.
-/

namespace Interpolation.Scalar

variable (R H L F : Type*) [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup L] [Module R L] [AddCommGroup F] [Module R F]

/-- A comparison from the extension R → H → L to R → R → F,
with multiplication by the regular element r on the lower left. -/
structure Diagram (r : R) where
  j : R →ₗ[R] H
  q : H →ₗ[R] L
  e : H →ₗ[R] R
  red : R →ₗ[R] F
  d : L →ₗ[R] F
  regular : IsLeftRegular r
  exact_at_H : ∀ x, q x = 0 ↔ ∃ a, j a = x
  onto : Function.Surjective q
  killed : ∀ y : L, r • y = 0
  left_square : ∀ a, e (j a) = r * a
  right_square : ∀ x, d (q x) = red (e x)
  exact_at_R : ∀ a, red a = 0 ↔ r ∣ a

/-- The submodule H[r]. -/
def torsion (r : R) : Submodule R H :=
  LinearMap.ker (r • (LinearMap.id : H →ₗ[R] H))

variable {R H L F} {r : R}

namespace Diagram

variable (D : Diagram R H L F r)

theorem j_injective : Function.Injective D.j := by
  intro a b h
  apply D.regular
  simpa only [D.left_square] using congrArg D.e h

theorem q_j (a : R) : D.q (D.j a) = 0 :=
  (D.exact_at_H _).mpr ⟨a, rfl⟩

private theorem joint_kernel (x : H) (hq : D.q x = 0) (he : D.e x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := (D.exact_at_H _).mp hq
  have ha : a = 0 := D.regular (by
    change r * a = r * 0
    rw [← D.left_square, he, mul_zero])
  rw [ha, map_zero]

theorem torsion_iff (x : H) : r • x = 0 ↔ D.e x = 0 := by
  constructor
  · intro hx
    apply D.regular
    change r * D.e x = r * 0
    rw [← smul_eq_mul, ← map_smul, hx, map_zero, mul_zero]
  · intro he
    apply D.joint_kernel
    · rw [map_smul, D.killed]
    · rw [map_smul, he, smul_zero]

/-- Restriction of q to the torsion of H. -/
def comparison : torsion R H r →ₗ[R] LinearMap.ker D.d :=
  (D.q.comp (torsion R H r).subtype).codRestrict _ (by
    intro x
    change D.d (D.q x.val) = 0
    rw [D.right_square, (D.torsion_iff x.val).mp x.property, map_zero])

/-- The quotient maps H[r] bijectively onto ker d. -/
theorem comparison_bijective : Function.Bijective D.comparison := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply D.joint_kernel
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    · rw [map_sub, (D.torsion_iff x.val).mp x.property, (D.torsion_iff y.val).mp y.property, sub_zero]
  · intro z
    obtain ⟨x, hx⟩ := D.onto z.val
    have hz : D.red (D.e x) = 0 := by rw [← D.right_square, hx]; exact z.property
    obtain ⟨a, ha⟩ := (D.exact_at_R _).mp hz
    have h : r • (x - D.j a) = 0 := by
      rw [D.torsion_iff, map_sub, D.left_square, ha, sub_self]
    refine ⟨⟨x - D.j a, h⟩, Subtype.ext ?_⟩
    change D.q (x - D.j a) = z.val
    rw [map_sub, hx, D.q_j, sub_zero]

/-- The canonical linear equivalence H[r] ≃ ker d induced by q. -/
noncomputable def comparisonEquiv : torsion R H r ≃ₗ[R] LinearMap.ker D.d :=
  LinearEquiv.ofBijective D.comparison D.comparison_bijective

/-- Vanishing of r-torsion is exactly injectivity of the residual comparison. -/
theorem torsion_free_iff :
    (∀ x : H, r • x = 0 → x = 0) ↔ Function.Injective D.d := by
  constructor
  · intro ht x y he
    have h : x - y ∈ LinearMap.ker D.d := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    obtain ⟨z, hz⟩ := D.comparison_bijective.2 ⟨x - y, h⟩
    have hz' : z = 0 := Subtype.ext (ht _ z.property)
    rw [hz', map_zero] at hz
    exact sub_eq_zero.mp (congrArg Subtype.val hz.symm)
  · intro hd x hx
    let z : torsion R H r := ⟨x, hx⟩
    have hz : D.comparison z = 0 := by
      apply Subtype.ext
      apply hd
      exact (LinearMap.mem_ker.mp (D.comparison z).property).trans (map_zero D.d).symm
    exact congrArg Subtype.val (D.comparison_bijective.1 (hz.trans (map_zero _).symm))

end Diagram

section Lattice

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
  (l : ℚ_[p] →+ V)
  (lattice : ∀ q : ℚ_[p], l q = 0 ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = q)

include lattice

/-- Two characters agree on the image of the cut after division by
p^k precisely when their parameters agree modulo p^k. -/
theorem divided_eq (a b : ℤ_[p]) (k : ℕ) :
    l (a / (p : ℚ_[p]) ^ k) = l (b / (p : ℚ_[p]) ^ k) ↔
      (p : ℤ_[p]) ^ k ∣ a - b := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← sub_eq_zero, ← map_sub, ← sub_div, lattice]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      mul_comm, (eq_div_iff (pow_ne_zero k hp)).mp hz]
  · rintro ⟨z, hz⟩
    refine ⟨z, (eq_div_iff (pow_ne_zero k hp)).mpr ?_⟩
    rw [← PadicInt.coe_sub, hz, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast, mul_comm]

/-- Test the slice character on the cut, then on its p-power divisions.
The scalar exists integrally and has all the prescribed reductions. -/
theorem integral (γ : ℚ_[p]) (a : ℕ → ℤ_[p]) (h : l γ = 0)
    (divided : ∀ k : ℕ, l (γ / (p : ℚ_[p]) ^ k) = l (a k / (p : ℚ_[p]) ^ k)) :
    ∃! z : ℤ_[p], (z : ℚ_[p]) = γ ∧ ∀ k, (p : ℤ_[p]) ^ k ∣ z - a k := by
  obtain ⟨z, rfl⟩ := (lattice γ).mp h
  refine ⟨z, ⟨rfl, fun k => (divided_eq l lattice z (a k) k).mp (divided k)⟩, ?_⟩
  exact fun _ hx => Subtype.ext hx.1

omit lattice in
/-- In coordinates on the two residual lines, torsion-freeness is exactly
primitivity of the integral scalar. -/
theorem primitive [Module ℤ_[p] H] [Module ℤ_[p] L] [Module ℤ_[p] F]
    (D : Diagram ℤ_[p] H L F p) (eL : L ≃+ ZMod p) (eF : F ≃+ ZMod p)
    (z : ℤ_[p]) (residue : ∀ x, eF (D.d x) = PadicInt.toZMod z * eL x) :
    (∀ x : H, (p : ℤ_[p]) • x = 0 → x = 0) ↔ IsUnit z := by
  have hu : PadicInt.toZMod z ≠ 0 ↔ IsUnit z := by
    rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  rw [D.torsion_free_iff, ← hu]
  constructor
  · intro inj he
    have h : D.d (eL.symm 1) = D.d 0 := by
      apply eF.injective
      rw [residue, residue, he, zero_mul, zero_mul]
    exact one_ne_zero (show (1 : ZMod p) = 0 by simpa using congrArg eL (inj h))
  · intro hz x y h
    apply eL.injective
    apply mul_left_cancel₀ hz
    rw [← residue, ← residue, h]

end Lattice

end Interpolation.Scalar

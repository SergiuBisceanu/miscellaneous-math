import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-! Rotational covariance on a cyclic probe grid. No interpolation
or Fourier-series convergence hypothesis enters the selection rule. -/

namespace MagneticTorus

open ZMod ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- A shift by s sites multiplies the complex response by the same rotation. -/
def Covariant (s : ZMod N) (F : ZMod N → ℂ) : Prop :=
  ∀ j, F (j + s) = stdAddChar s * F j

/-- A cyclic eigenfunction has no Fourier coefficient of a different weight. -/
theorem weight_zero {s a k : ZMod N} {F : ZMod N → ℂ}
    (h : ∀ j, F (j + s) = stdAddChar a * F j)
    (hne : s * k ≠ a) : dft F k = 0 := by
  have he : stdAddChar a * dft F k = stdAddChar (s * k) * dft F k := by
    simp only [dft_apply, smul_eq_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun j ↦ ?_
    change _ = _ * (stdAddChar (-((j + s) * k)) * F (j + s))
    rw [h, ← mul_assoc (stdAddChar (s * k)), ← AddChar.map_add_eq_mul,
      show s * k + -((j + s) * k) = -(j * k) by ring]
    ring
  exact (mul_eq_mul_right_iff.mp he).resolve_left
    (fun e ↦ hne (injective_stdAddChar e.symm))

/-- The measured response is the real part of the two-drive response. -/
noncomputable def xDrive (F : ZMod N → ℂ) (j : ZMod N) : ℂ := (F j).re

/-- The allowed residues of a real scan obey sk = s or sk = -s modulo N. -/
theorem selection {s k : ZMod N} {F : ZMod N → ℂ} (h : Covariant s F)
    (hp : s * k ≠ s) (hm : s * k ≠ -s) : dft (xDrive F) k = 0 := by
  have hc : ∀ j, conj (F (j + s)) = stdAddChar (-s) * conj (F j) := by
    intro j
    rw [h, map_mul, AddChar.map_neg_eq_inv, stdAddChar_apply,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hs : (2 : ℂ) • xDrive F = F + fun j ↦ conj (F j) := by
    ext1 j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, xDrive, Complex.add_conj]
    push_cast
    rfl
  have hz := congrFun (congrArg (dft (N := N) (E := ℂ)) hs) k
  rw [map_smul, map_add, Pi.smul_apply, Pi.add_apply,
      weight_zero h hp, weight_zero (F := fun j ↦ conj (F j)) hc hm, add_zero, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- A 42-site scan has a common rotation of 21, 6, or 7 sites with the
two-, seven-, or twenty-four-fold body. These are all four forced zeros. -/
theorem table_zeros {F₂ F₇ F₂₄ : ZMod 42 → ℂ}
    (h₂ : Covariant 21 F₂) (h₇ : Covariant 6 F₇) (h₂₄ : Covariant 7 F₂₄) :
    dft (xDrive F₂) 8 = 0 ∧ dft (xDrive F₇) 3 = 0 ∧
    dft (xDrive F₂₄) 3 = 0 ∧ dft (xDrive F₂₄) 8 = 0 :=
  ⟨selection h₂ (by decide) (by decide), selection h₇ (by decide) (by decide),
   selection h₂₄ (by decide) (by decide), selection h₂₄ (by decide) (by decide)⟩

end MagneticTorus

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
The three-term Plücker relation splits a transposition off a cycle.
Conjugating the original permutation instead of its inverse keeps all
but three factors unchanged. In even degree both products coincide.
-/

namespace RotaPairs

open Equiv Finset

variable {ι R : Type*} [Fintype ι] [CommRing R]

omit [Fintype ι] in
/-- The two-by-two minors of two rows satisfy both hypotheses. -/
theorem plucker_minors (u v : ι → R) :
    let B := fun a b => u a * v b - v a * u b
    (∀ a b, B b a = -B a b) ∧
    (∀ j k l i, B j k * B l i = B j l * B k i + B j i * B l k) := by
  dsimp only
  constructor
  · intro a b
    ring
  · intro j k l i
    ring

/-- The product of matrix entries along the arrows of a permutation. -/
def permProduct (B : ι → ι → R) (π : Perm ι) : R := ∏ a, B a (π a)

/-- Reversing every arrow leaves an even number of sign changes. -/
theorem permProduct_inv (B : ι → ι → R) (hskew : ∀ a b, B b a = -B a b)
    (he : Even (Fintype.card ι)) (π : Perm ι) :
    permProduct B π⁻¹ = permProduct B π := by
  unfold permProduct
  rw [← Equiv.prod_comp π (fun a => B a (π⁻¹ a))]
  calc
    _ = ∏ a, -B a (π a) := by
      apply prod_congr rfl
      intro a _
      rw [Perm.inv_apply_self, hskew]
    _ = _ := by rw [prod_neg, card_univ, he.neg_one_pow, one_mul]

variable [DecidableEq ι]

private theorem factor_three (B : ι → ι → R) {i j l : ι}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (π : Perm ι) :
    permProduct B π =
      (∏ a ∈ univ \ {i, j, l}, B a (π a)) * (B i (π i) * (B j (π j) * B l (π l))) := by
  unfold permProduct
  rw [← prod_sdiff (subset_univ ({i,j,l} : Finset ι))]
  simp [hij, hil, hjl]

/-- Conjugate by the first edge, then split off a transposition. This form
of the identity has no parity assumption on the underlying set. -/
theorem plucker_product_conj (B : ι → ι → R) (hskew : ∀ a b, B b a = -B a b)
    (hpl : ∀ j k l i, B j k * B l i = B j l * B k i + B j i * B l k)
    (π : Perm ι) {i j : ι} (hij : i ≠ j) (hi : π i = j) (hj : π j ≠ i) :
    permProduct B π = -permProduct B (swap i j * π * swap i j) +
      permProduct B (swap i (π j) * π) := by
  let l := π⁻¹ i
  have hl : π l = i := π.apply_inv_self i
  have hil : i ≠ l := fun e => hij (hl.symm.trans ((congrArg π e.symm).trans hi))
  have hjl : j ≠ l := fun e => hj ((congrArg π e).trans hl)
  have hkj : π j ≠ j := fun e => hij (π.injective (hi.trans e.symm))
  let rest (σ : Perm ι) := ∏ a ∈ univ \ {i, j, l}, B a (σ a)
  have hrest (σ : Perm ι) (h : ∀ a, a ≠ i → a ≠ j → a ≠ l → σ a = π a) :
      rest σ = rest π := by
    refine prod_congr rfl fun a ha => ?_
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at ha
    rw [h a ha.1 ha.2.1 ha.2.2]
  have hconj : rest (swap i j * π * swap i j) = rest π := by
    apply hrest
    intro a hai haj hal
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hai haj]
    exact swap_apply_of_ne_of_ne (by rw [← hl]; exact π.injective.ne hal)
      (by rw [← hi]; exact π.injective.ne hai)
  have hsplit : rest (swap i (π j) * π) = rest π := by
    apply hrest
    intro a _ haj hal
    exact swap_apply_of_ne_of_ne (by rw [← hl]; exact π.injective.ne hal)
      (π.injective.ne haj)
  simp only [factor_three B hij hil hjl]
  unfold rest at hconj hsplit
  rw [hconj, hsplit]
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hi, hl,
    swap_apply_of_ne_of_ne hj hkj, swap_apply_of_ne_of_ne hil.symm hjl.symm,
    swap_apply_of_ne_of_ne hij.symm hkj.symm]
  rw [hpl j (π j) l i, hskew (π j) i, hskew i j, hskew j l]
  ring

/-- The version with the conjugated inverse permutation. -/
theorem plucker_product (B : ι → ι → R) (hskew : ∀ a b, B b a = -B a b)
    (hpl : ∀ j k l i, B j k * B l i = B j l * B k i + B j i * B l k)
    (he : Even (Fintype.card ι)) (π : Perm ι)
    {i j : ι} (hij : i ≠ j) (hi : π i = j) (hj : π j ≠ i) :
    permProduct B π = -permProduct B (swap i j * π⁻¹ * swap i j) +
      permProduct B (swap i (π j) * π) := by
  have ht := permProduct_inv B hskew he (swap i j * π * swap i j)
  rw [mul_inv_rev, mul_inv_rev, swap_inv, ← mul_assoc] at ht
  rw [ht]
  exact plucker_product_conj B hskew hpl π hij hi hj

/-- Applying any additive functional whose values form a class function gives
the doubling recurrence, without inverting two. -/
theorem plucker_double {S : Type*} [Ring S]
    (B : ι → ι → R) (hskew : ∀ a b, B b a = -B a b)
    (hpl : ∀ j k l i, B j k * B l i = B j l * B k i + B j i * B l k)
    (L : R →+ S) (v : Perm ι → S)
    (hv : ∀ σ, v σ = L (permProduct B σ))
    (hclass : ∀ σ τ, IsConj σ τ → v σ = v τ)
    (π : Perm ι) {i j : ι} (hij : i ≠ j) (hi : π i = j) (hj : π j ≠ i) :
    2 * v π = v (swap i (π j) * π) := by
  have h := congrArg L (plucker_product_conj B hskew hpl π hij hi hj)
  have hc : IsConj π (swap i j * π * swap i j) := by
    exact isConj_iff.mpr ⟨swap i j, by rw [swap_inv]⟩
  rw [map_add, map_neg, ← hv, ← hv, ← hv, ← hclass _ _ hc] at h
  rw [two_mul]
  exact add_eq_of_eq_neg_add h

end RotaPairs

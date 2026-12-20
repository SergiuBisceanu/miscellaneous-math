import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Uniqueness up to scale of the two-row weights

Splitting off a transposition doubles either weight. It strictly decreases
the number of points in cycles longer than two. The only terminal case
without a fixed point is a product of disjoint transpositions covering
the whole set, and these permutations form a single conjugacy class.
-/

namespace RotaPairs

open Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def longPoints (π : Perm ι) : Finset ι :=
  univ.filter fun x => π (π x) ≠ x

private theorem split_decreases (π : Perm ι) (i : ι) (hi : π (π i) ≠ i) :
    (longPoints (swap i (π (π i)) * π)).card < (longPoints π).card := by
  let s := swap i (π (π i))
  have hs (x : ι) (hx : π (π x) = x) : s x = x := by
    apply swap_apply_of_ne_of_ne
    · exact fun h => hi (h ▸ hx)
    · intro h
      apply hi
      apply π.injective
      apply π.injective
      rw [← h]
      exact hx
  have hsub : longPoints (s * π) ⊆ longPoints π := by
    intro x h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro hx
    apply (mem_filter.mp h).2
    rw [Perm.mul_apply, Perm.mul_apply, hs (π x) (congrArg π hx), hx, hs x hx]
  apply card_lt_card
  refine (ssubset_iff_of_subset hsub).mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
  have hpi : π i ≠ i := fun h => hi (by rw [h, h])
  have hj : s (π i) = π i :=
    swap_apply_of_ne_of_ne hpi (π.injective.ne hpi.symm)
  intro h
  apply (mem_filter.mp h).2
  rw [Perm.mul_apply, Perm.mul_apply, hj]
  exact swap_apply_right _ _

private theorem split_induction (P : Perm ι → Prop)
    (hf : ∀ π : Perm ι, ∀ i, π i = i → P π)
    (hb : ∀ π : Perm ι, (∀ i, π i ≠ i) → (∀ i, π (π i) = i) → P π)
    (hs : ∀ π : Perm ι, ∀ i, π (π i) ≠ i → P (swap i (π (π i)) * π) → P π) :
    ∀ π, P π := by
  intro π
  induction π using (measure fun σ : Perm ι => (longPoints σ).card).wf.induction with
  | h π ih =>
    by_cases hfix : ∃ i, π i = i
    · obtain ⟨i, hi⟩ := hfix
      exact hf π i hi
    by_cases hinv : ∀ i, π (π i) = i
    · exact hb π (fun i h => hfix ⟨i, h⟩) hinv
    obtain ⟨i, hi⟩ := not_forall.mp hinv
    exact hs π i hi (ih _ (split_decreases π i hi))

private theorem involution_type (π : Perm ι)
    (hf : ∀ i, π i ≠ i) (hi : ∀ i, π (π i) = i) :
    π.cycleType = Multiset.replicate (Fintype.card ι / 2) 2 := by
  have hp : π ^ 2 = 1 := by
    ext i
    rw [sq, Perm.mul_apply, hi, Perm.one_apply]
  have hall := Perm.pow_prime_eq_one_iff.mp hp
  have hrep : π.cycleType = Multiset.replicate π.cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hs : π.support = univ := by
    ext i
    simp [Perm.mem_support, hf]
  have h := π.sum_cycleType
  rw [hs, card_univ, hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
  exact Multiset.eq_replicate.mpr ⟨by omega, hall⟩

/-- The two columns of the value matrix are proportional in the sense
that every two by two minor vanishes. No division or choice of a
nonzero representative is needed. -/
theorem pair_uniqueness (v u : Perm ι → ℤ)
    (vc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π)
    (vf : ∀ i (π : Perm ι), π i = i → v π = 0)
    (vs : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π))
    (uc : ∀ π ρ : Perm ι, u (ρ * π * ρ⁻¹) = u π)
    (uf : ∀ i (π : Perm ι), π i = i → u π = 0)
    (us : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * u π = u (swap i (π j) * π)) :
    ∀ π τ, v π * u τ = u π * v τ := by
  have step (π τ : Perm ι) (i : ι) (hi : π (π i) ≠ i)
      (h : v (swap i (π (π i)) * π) * u τ = u (swap i (π (π i)) * π) * v τ) :
      v π * u τ = u π * v τ := by
    have hij : i ≠ π i := fun e => hi (by rw [← e, ← e])
    rw [← vs i (π i) hij π rfl hi, ← us i (π i) hij π rfl hi,
      mul_assoc, mul_assoc] at h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  apply split_induction
  · intro π i hi τ
    rw [vf i π hi, uf i π hi, zero_mul, zero_mul]
  · intro π hπ hπ'
    apply split_induction
    · intro τ i hi
      rw [uf i τ hi, vf i τ hi, mul_zero, mul_zero]
    · intro τ hτ hτ'
      have htype := (involution_type π hπ hπ').trans (involution_type τ hτ hτ').symm
      obtain ⟨ρ, rfl⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq htype)
      rw [vc, uc, mul_comm]
    · intro τ i hi ih
      rw [mul_comm (v π), mul_comm (u π), eq_comm]
      apply step τ π i hi
      rw [mul_comm _ (u π), mul_comm _ (v π)]
      exact ih.symm
  · intro π i hi ih τ
    exact step π τ i hi (ih τ)

/-- Summing the cross-products identifies a weight by its total
whenever the comparison weight has a nonzero total. -/
theorem pair_uniqueness_sum (v u : Perm ι → ℤ)
    (vc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π)
    (vf : ∀ i (π : Perm ι), π i = i → v π = 0)
    (vs : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π))
    (uc : ∀ π ρ : Perm ι, u (ρ * π * ρ⁻¹) = u π)
    (uf : ∀ i (π : Perm ι), π i = i → u π = 0)
    (us : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * u π = u (swap i (π j) * π)) (π : Perm ι) :
    v π * (∑ τ, u τ) = u π * ∑ τ, v τ := by
  rw [mul_sum, mul_sum]
  exact Fintype.sum_congr _ _ (pair_uniqueness v u vc vf vs uc uf us π)

end RotaPairs

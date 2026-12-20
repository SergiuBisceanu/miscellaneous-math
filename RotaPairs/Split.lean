import RotaPairs.Matching
import Mathlib.Tactic.Ring

/-!
# Counting ways to split off a transposition

Fix the arrow from i to j. For each k outside the pair, swapping the
images i and k takes the permutations with j ↦ k bijectively to those
with j ↦ i. The splitting relation doubles the weight under this map.
-/

namespace RotaPairs

open Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def arrowSum (v : Perm ι → ℤ) (i j k : ι) : ℤ :=
  ∑ π ∈ univ.filter (fun π : Perm ι => π i = j ∧ π j = k), v π

private theorem fixed_pair_sum (v : Perm ι → ℤ) (i j : ι)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0) :
    (∑ π ∈ fiber {i,j} {i,j}, v π) = arrowSum v i j i := by
  simp only [fiber, arrowSum, sum_filter, map_insert, map_singleton, Equiv.coe_toEmbedding]
  apply Fintype.sum_congr
  intro π
  by_cases hi : π i = i
  · simp [hfix i π hi]
  have he : ({π i, π j} : Finset ι) = {i,j} ↔ π i = j ∧ π j = i := by
    refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, pair_comm]⟩
    have hij' : π i ∈ ({i,j} : Finset ι) := by rw [← h]; simp
    have hji' : i ∈ ({π i,π j} : Finset ι) := by rw [h]; simp
    exact ⟨by simpa [hi] using hij',
      (mem_singleton.mp ((mem_insert.mp hji').resolve_left (Ne.symm hi))).symm⟩
  simp only [he]

private theorem unsplit_sum (v : Perm ι → ℤ) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hsplit : ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π)) :
    2 * arrowSum v i j k = arrowSum v i j i := by
  unfold arrowSum
  rw [sum_filter, sum_filter, mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (swap i k))
    (fun π : Perm ι => if π i = j ∧ π j = i then v π else 0)]
  apply Fintype.sum_congr
  intro π
  have he : (swap i k * π) i = j ∧ (swap i k * π) j = i ↔ π i = j ∧ π j = k := by
    rw [Perm.mul_apply, Perm.mul_apply]
    have hj : swap i k j = j := swap_apply_of_ne_of_ne hij.symm hkj.symm
    have h₁ := (swap i k).apply_eq_iff_eq (x := π i) (y := j)
    have h₂ := (swap i k).apply_eq_iff_eq (x := π j) (y := k)
    rw [hj] at h₁
    rw [swap_apply_right] at h₂
    exact and_congr h₁ h₂
  change _ = if (swap i k * π) i = j ∧ (swap i k * π) j = i then v (swap i k * π) else 0
  simp only [he]
  split
  · next h => simpa only [h.2] using hsplit π h.1 (h.2 ▸ hki)
  · exact mul_zero _

/-- Count the permutations through a fixed arrow, distinguishing the return
arrow, which already gives a transposition, from the other possibilities. -/
theorem split_count (v : Perm ι → ℤ) {i j : ι} (hij : i ≠ j)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0)
    (hsplit : ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π)) :
    2 * (∑ π ∈ univ.filter (fun π : Perm ι => π i = j), v π) =
      (Fintype.card ι : ℤ) * (∑ π ∈ fiber {i,j} {i,j}, v π) := by
  rw [fixed_pair_sum v i j hfix]
  let u := arrowSum v i j i
  have h (k : ι) : 2 * arrowSum v i j k =
      u + (if k = i then u else 0) - (if k = j then u else 0) := by
    by_cases hki : k = i
    · subst k
      simp [u, hij, two_mul]
    by_cases hkj : k = j
    · subst k
      have hz : arrowSum v i j j = 0 :=
        sum_eq_zero fun π hπ => hfix j π (mem_filter.mp hπ).2.2
      simp [hz, hij.symm]
    simp only [if_neg hki, if_neg hkj, add_zero, sub_zero]
    exact unsplit_sum v hij hki hkj hsplit
  have he := Fintype.sum_congr _ _ h
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), add_sub_cancel_right] at he
  rw [← sum_fiberwise _ (fun π : Perm ι => π j) v]
  simp only [filter_filter]
  exact he

/-- The transposition count in the notation of the three pair weights. -/
theorem pair_split_count (v : Perm ι → ℤ) {S : Finset ι} (hS : S.card = 2)
    {n : ℕ} (hn : n = Fintype.card ι) {μ W₂ W₁ W₀ : ℤ}
    (hsingle : ∀ i j : ι, i ≠ j →
      ((n : ℤ) - 1) * (∑ π ∈ univ.filter (fun π : Perm ι => π i = j), v π) = μ)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0)
    (hw : ∀ T : Finset ι, T.card = 2 →
      ∑ π ∈ fiber S T, v π =
        if (S ∩ T).card = 2 then W₂ else if (S ∩ T).card = 1 then W₁ else W₀)
    (hsplit : ∀ i j : ι, i ≠ j → ∀ π : Perm ι, π i = j → π j ≠ i →
      2 * v π = v (swap i (π j) * π)) :
    (n : ℤ) * ((n : ℤ) - 1) * W₂ = 2 * μ := by
  have hW := hw S hS
  rw [inter_self, if_pos hS] at hW
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hS
  have hs := split_count v hij hfix (hsplit i j hij)
  rw [hW, ← hn] at hs
  rw [← hsingle i j hij, mul_left_comm (2 : ℤ), hs]
  ring

end RotaPairs

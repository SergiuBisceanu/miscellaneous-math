import RotaPairs.Matching
import Mathlib.Tactic.Ring

/-!
Count the possible images of a fixed pair. The two orientations of each
target give the factor of two in the total weight.
-/

namespace RotaPairs

open Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem oriented_pair {a b : ι} (hab : a ≠ b) (x : ι) (w : ℤ) :
    (∑ y : ι, if ({a, b} : Finset ι) = {x, y} then w else 0) =
      (if a = x then w else 0) + (if b = x then w else 0) := by
  by_cases ha : a = x
  · subst x
    have e (y : ι) : ({a, b} : Finset ι) = {a, y} ↔ b = y := by
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have hby : b ∈ ({a, y} : Finset ι) := h ▸ (by simp : b ∈ ({a, b} : Finset ι))
      simpa [hab.symm] using hby
    simp [e, hab.symm]
  by_cases hb : b = x
  · subst x
    have e (y : ι) : ({a, b} : Finset ι) = {b, y} ↔ a = y := by
      refine ⟨fun h => ?_, fun h => by rw [← h, pair_comm]⟩
      have hay : a ∈ ({b, y} : Finset ι) := h ▸ (by simp : a ∈ ({a, b} : Finset ι))
      simpa [hab] using hay
    simp [e, hab]
  have e (y : ι) : ({a, b} : Finset ι) ≠ {x, y} := by
    intro h
    have hx : x ∈ ({a, b} : Finset ι) := by rw [h]; simp
    simp [Ne.symm ha, Ne.symm hb] at hx
  simp [e, ha, hb]

private theorem sum_pair_cases {S : Finset ι} (hS : S.card = 2) (u v : ℤ) :
    (∑ x : ι, if x ∈ S then u else v) =
      2 * u + ((Fintype.card ι : ℤ) - 2) * v := by
  calc
    _ = ∑ x : ι, ((if x ∈ S then u - v else 0) + v) := by
      refine Fintype.sum_congr _ _ fun x => ?_
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, hS,
        card_univ, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

private theorem target_sum (v : Perm ι → ℤ) {S : Finset ι} (hS : S.card = 2)
    {W₂ W₁ W₀ : ℤ}
    (hw : ∀ T : Finset ι, T.card = 2 →
      ∑ π ∈ fiber S T, v π =
        if (S ∩ T).card = 2 then W₂ else if (S ∩ T).card = 1 then W₁ else W₀)
    (x : ι) :
    (∑ y : ι, ∑ π ∈ fiber S {x, y}, v π) =
      if x ∈ S then W₂ + ((Fintype.card ι : ℤ) - 2) * W₁
      else 2 * W₁ + ((Fintype.card ι : ℤ) - 3) * W₀ := by
  have diag : (∑ π ∈ fiber S {x, x}, v π) = 0 := by
    apply sum_eq_zero
    intro π hπ
    have h := congrArg Finset.card (mem_filter.mp hπ).2
    simp [hS] at h
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    calc
      _ = ∑ y : ι, ((if y ∈ S then W₂ else W₁) - if x = y then W₂ else 0) := by
        refine Fintype.sum_congr _ _ fun y => ?_
        by_cases hxy : x = y
        · subst y; rw [diag]; simp [hx]
        rw [hw _ (card_pair hxy), inter_insert_of_mem hx]
        by_cases hy : y ∈ S
        · simp [inter_singleton_of_mem hy, card_pair hxy, hy, hxy]
        · simp [inter_singleton_of_notMem hy, hy, hxy]
      _ = _ := by
        rw [sum_sub_distrib, sum_pair_cases hS, sum_ite_eq, if_pos (mem_univ _)]
        ring
  · rw [if_neg hx]
    calc
      _ = ∑ y : ι, ((if y ∈ S then W₁ else W₀) - if x = y then W₀ else 0) := by
        refine Fintype.sum_congr _ _ fun y => ?_
        by_cases hxy : x = y
        · subst y; rw [diag]; simp [hx]
        rw [hw _ (card_pair hxy), inter_insert_of_notMem hx]
        by_cases hy : y ∈ S
        · simp [inter_singleton_of_mem hy, hy, hxy]
        · simp [inter_singleton_of_notMem hy, hy, hxy]
      _ = _ := by
        rw [sum_sub_distrib, sum_pair_cases hS, sum_ite_eq, if_pos (mem_univ _)]
        ring

/-- Double counting the image of one source pair gives both the intersection
and total count identities of the integer reduction. -/
theorem pair_double_count (v : Perm ι → ℤ) {S : Finset ι} (hS : S.card = 2)
    {n : ℕ} (hn : n = Fintype.card ι) {μ W₂ W₁ W₀ : ℤ}
    (hμ : μ = ∑ π, v π)
    (hsingle : ∀ i j : ι, i ≠ j →
      ((n : ℤ) - 1) * (∑ π ∈ univ.filter (fun π : Perm ι => π i = j), v π) = μ)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0)
    (hw : ∀ T : Finset ι, T.card = 2 →
      ∑ π ∈ fiber S T, v π =
        if (S ∩ T).card = 2 then W₂ else if (S ∩ T).card = 1 then W₁ else W₀) :
    ((n : ℤ) - 1) * (2 * W₂ + 2 * ((n : ℤ) - 2) * W₁) = 2 * μ ∧
    2 * W₂ + 4 * ((n : ℤ) - 2) * W₁ + ((n : ℤ) - 2) * ((n : ℤ) - 3) * W₀ =
      2 * μ := by
  subst n
  have ht := target_sum v hS hw
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
  let f (i j : ι) := ∑ π ∈ univ.filter (fun π : Perm ι => π i = j), v π
  have hrow (x : ι) :
      f a x + f b x =
        if x ∈ ({a,b} : Finset ι) then W₂ + ((Fintype.card ι : ℤ) - 2) * W₁
        else 2 * W₁ + ((Fintype.card ι : ℤ) - 3) * W₀ := by
    rw [← ht x]
    unfold f fiber
    simp only [sum_filter, map_insert, map_singleton, Equiv.coe_toEmbedding]
    rw [← sum_add_distrib, sum_comm (s := (univ : Finset ι))]
    apply Fintype.sum_congr
    intro π
    exact (oriented_pair (π.injective.ne hab) x (v π)).symm
  constructor
  · have hself : f a a = 0 := by
      exact sum_eq_zero fun π hπ => hfix a π (mem_filter.mp hπ).2
    have ha := hrow a
    rw [hself, zero_add, if_pos (by simp)] at ha
    have he : ((Fintype.card ι : ℤ) - 1) * f b a = μ := hsingle b a hab.symm
    rw [ha] at he
    rw [← he]
    ring
  · have htot (i : ι) : ∑ x, f i x = μ := by
      unfold f
      simp only [sum_filter]
      rw [sum_comm]
      simp [hμ]
    have h := Fintype.sum_congr _ _ hrow
    rw [sum_add_distrib, htot, htot, sum_pair_cases hS] at h
    calc
      _ = 2 * (W₂ + ((Fintype.card ι : ℤ) - 2) * W₁) +
          ((Fintype.card ι : ℤ) - 2) * (2 * W₁ + ((Fintype.card ι : ℤ) - 3) * W₀) := by
        ring
      _ = μ + μ := h.symm
      _ = 2 * μ := (two_mul μ).symm

end RotaPairs

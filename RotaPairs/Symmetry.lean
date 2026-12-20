import RotaPairs.Matching

/-!
# Consequences of conjugation invariance

Relabeling both the source and target by the same permutation preserves
the total weight of a fibre. Two pairs of sets are equivalent under
relabeling precisely when the four regions of their Venn diagrams have
the same sizes. The argument also covers singleton sets.
-/

namespace RotaPairs

open Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def region (S T : Finset ι) (x : ι) : Bool × Bool :=
  (decide (x ∈ S), decide (x ∈ T))

private theorem region_card (S T : Finset ι) (b : Bool × Bool) :
    Fintype.card {x // region S T x = b} =
      match b with
      | (false, false) => Fintype.card ι - (S.card + T.card - (S ∩ T).card)
      | (false, true) => T.card - (S ∩ T).card
      | (true, false) => S.card - (S ∩ T).card
      | (true, true) => (S ∩ T).card := by
  rw [Fintype.card_subtype]
  rcases b with ⟨_ | _, _ | _⟩
  · have h : univ.filter (fun x => region S T x = (false, false)) = (S ∪ T)ᶜ := by
      ext x
      simp [region]
    rw [h, card_compl, card_union]
  · have h : univ.filter (fun x => region S T x = (false, true)) = T \ S := by
      ext x
      simp [region, and_comm]
    rw [h, card_sdiff]
  · have h : univ.filter (fun x => region S T x = (true, false)) = S \ T := by
      ext x
      simp [region]
    rw [h, card_sdiff, inter_comm]
  · have h : univ.filter (fun x => region S T x = (true, true)) = S ∩ T := by
      ext x
      simp [region]
    rw [h]

/-- A common permutation maps both source and target to the new sets. -/
theorem exists_pair_relabel {S T S' T' : Finset ι}
    (hS : S.card = S'.card) (hT : T.card = T'.card)
    (hI : (S ∩ T).card = (S' ∩ T').card) :
    ∃ ρ : Perm ι, S.map ρ.toEmbedding = S' ∧ T.map ρ.toEmbedding = T' := by
  have h (b : Bool × Bool) :
      Fintype.card {x // region S T x = b} = Fintype.card {x // region S' T' x = b} := by
    rw [region_card, region_card, hS, hT, hI]
  let e := fun b => Fintype.equivOfCardEq (h b)
  let ρ := Equiv.ofFiberEquiv e
  have hm (x : ι) : region S' T' x = region S T (ρ.symm x) := by
    rw [← Equiv.ofFiberEquiv_map e]
    exact congrArg (region S' T') (ρ.apply_symm_apply x).symm
  refine ⟨ρ, ?_, ?_⟩
  · ext x
    rw [mem_map_equiv]
    simpa [region] using congrArg Prod.fst (hm x).symm
  · ext x
    rw [mem_map_equiv]
    simpa [region] using congrArg Prod.snd (hm x).symm

/-- A class function has equal fibre sums on equally sized diagrams. -/
theorem fiber_sum_eq (v : Perm ι → ℤ)
    (hc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π)
    {S T S' T' : Finset ι} (hS : S.card = S'.card) (hT : T.card = T'.card)
    (hI : (S ∩ T).card = (S' ∩ T').card) :
    ∑ π ∈ fiber S T, v π = ∑ π ∈ fiber S' T', v π := by
  obtain ⟨ρ, rfl, rfl⟩ := exists_pair_relabel hS hT hI
  unfold fiber
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (MulAut.conj ρ).toEquiv
    (fun π : Perm ι => if (S.map ρ.toEmbedding).map π.toEmbedding =
      T.map ρ.toEmbedding then v π else 0)]
  apply Fintype.sum_congr
  intro π
  change _ = if (S.map ρ.toEmbedding).map (ρ * π * ρ⁻¹).toEmbedding =
    T.map ρ.toEmbedding then v (ρ * π * ρ⁻¹) else 0
  have hm : (S.map ρ.toEmbedding).map (ρ * π * ρ⁻¹).toEmbedding =
      (S.map π.toEmbedding).map ρ.toEmbedding := by
    rw [map_map, map_map]
    change S.map (ρ * π * ρ⁻¹ * ρ).toEmbedding = S.map (ρ * π).toEmbedding
    rw [inv_mul_cancel_right]
  simp only [hm, Finset.map_inj, hc]

/-- The diagonal contributes zero, and each other single image has the
same total weight. -/
theorem single_image_count (v : Perm ι → ℤ)
    (hc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π)
    (hfix : ∀ (i : ι) (π : Perm ι), π i = i → v π = 0)
    {n : ℕ} (hn : n = Fintype.card ι) {μ : ℤ} (hμ : μ = ∑ π, v π) :
    ∀ i j : ι, i ≠ j →
      ((n : ℤ) - 1) * (∑ π ∈ univ.filter (fun π : Perm ι => π i = j), v π) = μ := by
  intro i j hij
  subst n
  let f (x : ι) := ∑ π ∈ univ.filter (fun π : Perm ι => π i = x), v π
  have he (x : ι) : f x = f j - (if i = x then f j else 0) := by
    by_cases hix : i = x
    · subst x
      rw [if_pos rfl, sub_self]
      exact sum_eq_zero fun π hπ => hfix i π (mem_filter.mp hπ).2
    rw [if_neg hix, sub_zero]
    have h := fiber_sum_eq v hc (S := {i}) (T := {x}) (S' := {i}) (T' := {j})
      rfl (by simp) (by simp [Ne.symm hix, Ne.symm hij])
    simpa [f, fiber] using h
  have ht : ∑ x, f x = μ := by
    unfold f
    simp only [sum_filter]
    rw [sum_comm]
    simp [hμ]
  change ((Fintype.card ι : ℤ) - 1) * f j = μ
  rw [← ht, Fintype.sum_congr _ _ he, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq, if_pos (mem_univ i), sub_mul, one_mul]

/-- For each overlap size select the common weight, or zero if there
are no such pairs of sets. -/
private theorem weight_at_overlap (v : Perm ι → ℤ)
    (hc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π) (d : ℕ) :
    ∃ z : ℤ, ∀ S T : Finset ι, S.card = 2 → T.card = 2 → (S ∩ T).card = d →
      ∑ π ∈ fiber S T, v π = z := by
  by_cases h : ∃ S T : Finset ι, S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = d
  · obtain ⟨S, T, hS, hT, hI⟩ := h
    refine ⟨∑ π ∈ fiber S T, v π, ?_⟩
    intro S' T' hS' hT' hI'
    exact fiber_sum_eq v hc (hS'.trans hS.symm) (hT'.trans hT.symm) (hI'.trans hI.symm)
  · exact ⟨0, fun S T hS hT hI => False.elim (h ⟨S, T, hS, hT, hI⟩)⟩

/-- All source and target pairs share three integer weights according
to the size of their intersection. -/
theorem pair_weights_of_class (v : Perm ι → ℤ)
    (hc : ∀ π ρ : Perm ι, v (ρ * π * ρ⁻¹) = v π) :
    ∃ W₂ W₁ W₀ : ℤ, ∀ S T : Finset ι, S.card = 2 → T.card = 2 →
      ∑ π ∈ fiber S T, v π =
        if (S ∩ T).card = 2 then W₂ else if (S ∩ T).card = 1 then W₁ else W₀ := by
  obtain ⟨W₂, h₂⟩ := weight_at_overlap v hc 2
  obtain ⟨W₁, h₁⟩ := weight_at_overlap v hc 1
  obtain ⟨W₀, h₀⟩ := weight_at_overlap v hc 0
  refine ⟨W₂, W₁, W₀, ?_⟩
  intro S T hS hT
  split
  · exact h₂ S T hS hT ‹_›
  split
  · exact h₁ S T hS hT ‹_›
  · have hle := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
    exact h₀ S T hS hT (by omega)

end RotaPairs

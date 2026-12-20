import RotaPairs.Matching

/-! Pairing an even index set and choosing two marked vectors. -/

namespace RotaPairs

open Finset

private theorem pair_partition {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (he : Even s.card) : ∃ M : Finset (Finset ι),
    (∀ U ∈ M, U.card = 2) ∧
    ∀ j : ι, (M.filter fun U => j ∈ U).card = if j ∈ s then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hz : s.card = 0
    · exact ⟨∅, by simp [card_eq_zero.mp hz]⟩
    have hs : 2 ≤ s.card := by rw [Nat.even_iff] at he; omega
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq hs
    have hne : U.Nonempty := card_pos.mp (by omega)
    have hrest : Even (s \ U).card := by
      rw [card_sdiff_of_subset hU, hc]
      exact he.tsub even_two
    obtain ⟨M, hp, hd⟩ := ih _ (sdiff_ssubset hU hne) hrest
    refine ⟨insert U M, ?_, ?_⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl | hv
      · exact hc
      · exact hp V hv
    · intro j
      rw [filter_insert]
      by_cases hj : j ∈ U
      · have hempty : (M.filter fun V => j ∈ V) = ∅ := by
          rw [← card_eq_zero, hd]
          simp [hj]
        simp [hj, hU hj, hempty]
      · simp [hj, hd]

/-- Every finite set of even cardinality has a perfect matching. -/
theorem exists_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (he : Even (Fintype.card ι)) : ∃ M : Finset (Finset ι), Matching M := by
  obtain ⟨M, hp, hd⟩ := pair_partition (univ : Finset ι) (by rwa [card_univ])
  exact ⟨M, hp, by simpa using hd⟩

/-- Two distinct labels can be marked whenever there are at least two. -/
theorem exists_marked {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) : ∃ U : Finset ι, U.card = 2 := by
  obtain ⟨U, _, hc⟩ := exists_subset_card_eq (show 2 ≤ (univ : Finset ι).card by rwa [card_univ])
  exact ⟨U, hc⟩

end RotaPairs

import RotaPairs.Expand

/-!
# A missing symbol forces the completion sum to vanish

A coordinate basis can send a given symbol to just one output column.
If there are more columns still missing that symbol than rows left to
fill, every completion has a column whose matrix has a zero row.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

theorem potential_eq_zero_of_missing (is : List ι) (A : Table ι K) (s : ι)
    (covered : Finset ι) (hcov : ∀ j ∉ covered, ∀ k, A j s k = 0)
    (hsize : covered.card + is.length < Fintype.card ι) : potential is A = 0 := by
  induction is generalizing A covered with
  | nil =>
    have hlt : covered.card < (Finset.univ : Finset ι).card := by simpa using hsize
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [potential_nil, score]
    exact Finset.prod_eq_zero hj (Matrix.det_eq_zero_of_row_eq_zero s (hcov j hj'))
  | cons i is ih =>
    rw [potential_cons, signedStep]
    apply Finset.sum_eq_zero
    intro σ _
    apply mul_eq_zero_of_right
    apply ih (place A i 1 σ) (insert (σ.symm s) covered)
    · intro j hj k
      obtain ⟨hne, hnot⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      by_cases hk : k = i
      · have hjs : s ≠ σ j := fun h => hne (σ.eq_symm_apply.mpr h.symm)
        rw [hk, place_here, Matrix.one_apply, if_neg hjs]
      · rw [place_elsewhere A hk, hcov j hnot]
    · have hcard := Finset.card_insert_le (σ.symm s) covered
      rw [List.length_cons] at hsize
      omega

/-- Only bijective choices of coordinate symbols contribute to the second row. -/
theorem potential_placeCoords_not_bijective (first i : ι) (is : List ι)
    (hd : (first :: i :: is).Nodup) :
    ∀ f : ι → ι, ¬ Function.Bijective f →
      potential is (placeCoords (place (0 : Table ι K) first 1 1) i f) = 0 := by
  intro f hf
  have hn : ¬ Function.Surjective f := mt Finite.surjective_iff_bijective.mp hf
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨s, hs⟩ := hn
  apply potential_eq_zero_of_missing is _ s {s}
  · intro j hj k
    have hjs : s ≠ j := Ne.symm (mt Finset.mem_singleton.mpr hj)
    unfold placeCoords
    by_cases hk : k = i
    · simp [hk, Matrix.one_apply, Ne.symm (hs j)]
    · rw [Matrix.updateCol_ne hk]
      by_cases hk' : k = first
      · simp [hk', place_here, hjs]
      · rw [place_elsewhere _ hk']
        rfl
  · have hcard := hd.length_le_card
    simp only [List.length_cons] at hcard
    rw [Finset.card_singleton]
    omega

end
end RotaPairs

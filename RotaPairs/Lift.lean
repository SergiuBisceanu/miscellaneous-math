import RotaPairs.Expand

/-!
# Reduction of the integer completion sum

Coordinate placements, permutation signs and determinants all commute
with the canonical map from the integers to any commutative ring.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def castTable (K : Type*) [CommRing K] (A : Table ι ℤ) : Table ι K :=
  fun j => (A j).map (fun x => (x : K))

omit [Fintype ι] in
private theorem castTable_place (K : Type*) [CommRing K] (A : Table ι ℤ)
    (i : ι) (σ : Perm ι) :
    castTable K (place A i 1 σ) = place (castTable K A) i 1 σ := by
  funext j
  ext r k
  by_cases hk : k = i
  · simp [castTable, hk, place_here, one_apply]
  · rw [place_elsewhere _ hk]
    simp only [castTable, map_apply, place_elsewhere _ hk]

private theorem cast_potential (K : Type*) [CommRing K] (is : List ι) (A : Table ι ℤ) :
    ((potential is A : ℤ) : K) = potential is (castTable K A) := by
  induction is generalizing A with
  | nil => simp only [potential_nil, score, Int.cast_prod, Int.cast_det, castTable]
  | cons i is ih =>
    simp only [potential_cons, signedStep, Int.cast_sum, Int.cast_mul, Int.cast_id, ih, castTable_place]

/-- The signed completion count over a field is the image of its integer value. -/
theorem cast_w (K : Type*) [Field K] (first i : ι) (is : List ι) (π : Perm ι) :
    ((w (place (0 : Table ι ℤ) first 1 1) i is π : ℤ) : K) =
      w (place (0 : Table ι K) first 1 1) i is π := by
  have hz : castTable K (0 : Table ι ℤ) = 0 := by
    funext j
    exact Matrix.map_zero _ Int.cast_zero
  simp only [w, Int.cast_mul, Int.cast_id, cast_potential, castTable_place, hz]

end
end RotaPairs

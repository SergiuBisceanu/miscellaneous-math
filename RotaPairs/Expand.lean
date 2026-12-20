import RotaPairs.Placement

/-!
# Expansion of an arriving basis in coordinates

Each column chooses a coordinate symbol independently. The product of
its coefficients factors out of every signed completion. If nonbijective
symbol assignments vanish, only permutations remain.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Row `i` places the coordinate vector indexed by `f j` in column `j`. -/
def placeCoords (A : Table ι K) (i : ι) (f : ι → ι) : Table ι K :=
  fun j => (A j).updateCol i (fun r => (1 : Matrix ι ι K) r (f j))

/-- The signed completion count for prescribed permutation `π` in row `i`. -/
def w (A : Table ι K) (i : ι) (is : List ι) (π : Perm ι) : K :=
  ((Perm.sign π : ℤ) : K) * potential is (place A i 1 π)

theorem det_placeCoords (A : Table ι K) (i : ι) (f : ι → ι) (j : ι) :
    (placeCoords A i f j).det = cofactorTable A i j (f j) := by
  unfold placeCoords
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  change ((A j).adjugate * (1 : Matrix ι ι K)) i (f j) = _
  rw [Matrix.mul_one]
  rfl

theorem expand_score (A : Table ι K) (i : ι) (B : Matrix ι ι K) (τ : Perm ι) :
    score (place A i B τ) =
      ∑ f : ι → ι, (∏ j, B (f j) (τ j)) * score (placeCoords A i f) := by
  simp only [score, det_place, Matrix.mul_apply, det_placeCoords]
  rw [Fintype.prod_sum (κ := fun _ : ι => ι)]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, mul_comm]

omit [Fintype ι] in
theorem placeCoords_comm (A : Table ι K) {i k : ι} (h : i ≠ k)
    (f : ι → ι) (B : Matrix ι ι K) (τ : Perm ι) :
    place (placeCoords A i f) k B τ = placeCoords (place A k B τ) i f := by
  funext j
  exact Matrix.updateCol_comm (A j) h _ _

/-- Coordinate expansion before using any vanishing criterion. -/
theorem expand_potential (A : Table ι K) (i : ι) (is : List ι)
    (hi : i ∉ is) (B : Matrix ι ι K) (τ : Perm ι) :
    potential is (place A i B τ) =
      ∑ f : ι → ι, (∏ j, B (f j) (τ j)) * potential is (placeCoords A i f) := by
  induction is generalizing A with
  | nil => exact expand_score A i B τ
  | cons k ks ih =>
    obtain ⟨hik, hiks⟩ : i ≠ k ∧ i ∉ ks := by simpa only [List.mem_cons, not_or] using hi
    simp only [potential_cons, signedStep, place_comm A hik B, ih _ hiks, Finset.mul_sum,
      placeCoords_comm A hik]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_left_comm]

/-- The factor on the coefficient of `ρ` changes the placement sign into
the sign of the coordinate permutation `ρ * τ`. -/
private theorem sign_factor (ρ τ : Perm ι) :
    ((Perm.sign ρ : ℤ) : K) * ((Perm.sign (ρ * τ) : ℤ) : K) =
      ((Perm.sign τ : ℤ) : K) := by
  rw [← Int.cast_mul, ← Units.val_mul, Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]

/-- Signed expansion in the actual basis in a row of fixed placement
`τ`. The only additional input is vanishing for nonbijective assignments. -/
theorem expand_second (A : Table ι K) (i : ι) (is : List ι)
    (hi : i ∉ is) (B : Matrix ι ι K) (τ : Perm ι)
    (hv : ∀ f : ι → ι, ¬ Function.Bijective f → potential is (placeCoords A i f) = 0) :
    ((Perm.sign τ : ℤ) : K) * potential is (place A i B τ) =
      ∑ ρ : Perm ι, (((Perm.sign ρ : ℤ) : K) * ∏ k, B (ρ k) k) * w A i is (ρ * τ) := by
  rw [expand_potential A i is hi, Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (fun ρ : Perm ι => ⇑(ρ * τ)) ?_ _ _ ?_ ?_
  · intro ρ ρ' h
    exact mul_right_cancel (Equiv.ext (congrFun h))
  · intro f hf
    have hn : ¬ Function.Bijective f := by
      intro hbij
      apply hf
      refine ⟨Equiv.ofBijective f hbij * τ⁻¹, ?_⟩
      change ⇑(Equiv.ofBijective f hbij * τ⁻¹ * τ) = f
      rw [inv_mul_cancel_right]
      rfl
    rw [hv f hn, mul_zero, mul_zero]
  · intro ρ
    unfold w
    have hp : (∏ j, B ((ρ * τ) j) (τ j)) = ∏ j, B (ρ j) j :=
      Equiv.prod_comp τ (fun j => B (ρ j) j)
    rw [hp, mul_mul_mul_comm, sign_factor]
    rfl

end
end RotaPairs

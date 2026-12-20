import RotaPairs.Expand
import RotaPairs.Normalize

/-!
# Relabeling and linear changes in the completion sum

A common linear map acts on the terminal determinants and on each future
basis. Keeping both determinant factors avoids a division over the integers.
Reindexing the output columns contributes one sign per future placement.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Covariance without any invertibility requirement. -/
theorem potential_transform_det (B : Matrix ι ι K) (is : List ι)
    (hd : is.Nodup) (A : Table ι K) :
    B.det ^ is.length * potential is (transformTable B A) =
      B.det ^ Fintype.card ι * potential is A := by
  induction is generalizing A with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, potential_nil, score, transformTable,
      Matrix.det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  | cons i is ih =>
    obtain ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    rw [List.length_cons, pow_succ, mul_assoc, ← signedStep_potential i B is hi]
    rw [potential_cons]
    unfold signedStep
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have h := ih hd' (place A i 1 σ)
    rw [transform_place, Matrix.mul_one] at h
    rw [mul_left_comm, h, mul_left_comm]

theorem potential_transform (B : Matrix ι ι K) (hB : B.det = 1)
    (is : List ι) (hd : is.Nodup) (A : Table ι K) :
    potential is (transformTable B A) = potential is A := by
  simpa only [hB, one_pow, one_mul] using potential_transform_det B is hd A

private theorem sign_even (ρ : Perm ι) {n : ℕ} (he : Even n) :
    ((Perm.sign ρ : ℤ) : K) ^ n = 1 := by
  obtain ⟨m, hm⟩ := he
  rw [hm, ← two_mul, pow_mul, sq, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_pow]

/-- An even number of future rows absorbs the sign of a column permutation. -/
theorem potential_reindex_pow (ρ : Perm ι) (is : List ι) (A : Table ι K) :
    potential is (A ∘ ρ) = ((Perm.sign ρ : ℤ) : K) ^ is.length * potential is A := by
  induction is generalizing A with
  | nil =>
    simp only [potential_nil, List.length_nil, pow_zero, one_mul, score, Function.comp_apply]
    exact Equiv.prod_comp ρ (fun j => (A j).det)
  | cons i is ih =>
    simp only [potential_cons, signedStep, List.length_cons, pow_succ, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight ρ)
      (fun σ : Perm ι => ((Perm.sign σ : ℤ) : K) * potential is (place (A ∘ ρ) i 1 σ))]
    apply Fintype.sum_congr
    intro σ
    change ((Perm.sign (σ * ρ) : ℤ) : K) * potential is (place A i 1 σ ∘ ρ) = _
    rw [ih, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ac_rfl

theorem potential_reindex (ρ : Perm ι) (is : List ι) (he : Even is.length)
    (A : Table ι K) : potential is (A ∘ ρ) = potential is A := by
  rw [potential_reindex_pow, sign_even ρ he, one_mul]

/-- Simultaneously permute coordinates in every vector. -/
theorem potential_coordinates (ρ : Perm ι) (is : List ι) (hd : is.Nodup)
    (he : Even is.length) (hn : Even (Fintype.card ι)) (A : Table ι K) :
    potential is (fun j => Matrix.of (fun r k => A j (ρ r) k)) = potential is A := by
  let P := (1 : Matrix ι ι K).submatrix ρ id
  have hp : P.det = ((Perm.sign ρ : ℤ) : K) := by
    unfold P
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
  have ht : transformTable P A = fun j => Matrix.of (fun r k => A j (ρ r) k) := by
    funext j
    ext r k
    simp [transformTable, P, Matrix.mul_apply, Matrix.one_apply]
  have h := potential_transform_det P is hd A
  rwa [hp, sign_even ρ he, sign_even ρ hn, one_mul, one_mul, ht] at h

theorem potential_swap (a c : ι) (is : List ι) (hd : is.Nodup)
    (he : Even is.length) (hn : Even (Fintype.card ι)) (A : Table ι K) :
    potential is (fun j => Matrix.of (fun r k => A j (swap a c r) k)) = potential is A :=
  potential_coordinates (swap a c) is hd he hn A

omit [Fintype ι] in
private theorem conjugate_table (first i : ι) (π ρ : Perm ι) :
    place (place (0 : Table ι K) first 1 1) i 1 (ρ * π * ρ⁻¹) =
      fun j => Matrix.of (fun r k =>
        place (place (0 : Table ι K) first 1 1) i 1 π (ρ⁻¹ j) (ρ⁻¹ r) k) := by
  funext j
  ext r k
  rw [Matrix.of_apply]
  by_cases hk : k = i
  · subst k
    rw [place_here, place_here, Matrix.one_apply, Matrix.one_apply,
      Perm.mul_apply, Perm.mul_apply]
    simp only [show ρ⁻¹ r = ρ.symm r from rfl, Equiv.symm_apply_eq]
  rw [place_elsewhere _ hk, place_elsewhere _ hk]
  by_cases hfirst : k = first
  · subst k
    rw [place_here, place_here, Matrix.one_apply, Matrix.one_apply]
    simp
  rw [place_elsewhere _ hfirst, place_elsewhere _ hfirst]
  rfl

/-- Renaming columns and symbols simultaneously leaves the integer
completion weight invariant. -/
theorem w_conjugate (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (he : Even is.length) (he' : Even (Fintype.card ι)) (π ρ : Perm ι) :
    w (place (0 : Table ι ℤ) first 1 1) i is (ρ * π * ρ⁻¹) =
      w (place (0 : Table ι ℤ) first 1 1) i is π := by
  have hs : Perm.sign (ρ * π * ρ⁻¹) = Perm.sign π := by
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv,
      mul_comm (Perm.sign ρ) (Perm.sign π), mul_assoc, Int.units_mul_self, mul_one]
  have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
  let A := place (place (0 : Table ι ℤ) first 1 1) i 1 π
  unfold w
  rw [hs, conjugate_table]
  exact congrArg (((Perm.sign π : ℤ) : ℤ) * ·)
    ((potential_coordinates ρ⁻¹ is hi he he' (A ∘ ρ.symm)).trans (potential_reindex ρ⁻¹ is he A))

end
end RotaPairs

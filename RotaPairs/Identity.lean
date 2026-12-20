import RotaPairs.Sequential

/-!
# The restricted determinant identity

The later matrices may be arbitrary. The first is nonsingular so that
its columns can serve as coordinates. Each legal second placement
occurs in exactly one summand of the outer sum over pairs.
-/

namespace RotaPairs
open Equiv Finset

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Fill all remaining rows with the given matrices, summing the products
of the column determinants with the signs of the row permutations. -/
def signedCompletion (D : ι → Matrix ι ι K) : List ι → Table ι K → K :=
  List.foldr (fun i f => signedStep i (D i) f) score

theorem completion_cons (D : ι → Matrix ι ι K) (i : ι) (is : List ι) :
    signedCompletion D (i :: is) = signedStep i (D i) (signedCompletion D is) := rfl

theorem signedCompletion_eq (D : ι → Matrix ι ι K) (is : List ι)
    (hd : is.Nodup) (A : Table ι K) :
    signedCompletion D is A = (∏ j ∈ is.toFinset, (D j).det) * potential is A := by
  induction is generalizing A with
  | nil => simp [signedCompletion, potential_nil]
  | cons i is ih =>
    obtain ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    rw [completion_cons, List.toFinset_cons, prod_insert (by simpa using hi)]
    calc
      _ = (∏ j ∈ is.toFinset, (D j).det) * signedStep i (D i) (potential is) A := by
        rw [signedStep, signedStep, mul_sum]
        apply Fintype.sum_congr
        intro σ
        rw [ih hd', mul_left_comm]
      _ = _ := by rw [signedStep_potential _ _ _ hi, mul_left_comm, mul_assoc]

private theorem potential_two_rows (first i : ι) (is : List ι) (hd : is.Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (τ : Perm ι) :
    potential is (place (place 0 first B 1) i C τ) =
      B.det ^ 2 * potential is (place (place 0 first 1 1) i (B⁻¹ * C) τ) := by
  have hz : transformTable B 0 = 0 := by
    funext j
    exact Matrix.mul_zero B
  have hc : B * (B⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul]
  have h := potential_transform_det B is hd (place (place 0 first 1 1) i (B⁻¹ * C) τ)
  rw [transform_place, transform_place, hz, Matrix.mul_one, hc, ← hl, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hB) h

variable {p : ℕ} [CharP K p]

/-- The full determinant identity for a regular graph of degree d. -/
theorem determinant_identity (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (D : ι → Matrix ι ι K)
    {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d) {U : Finset ι} (hU : U.card = 2) :
    ∑ S ∈ M, ∑ τ ∈ fiber S U, ((Perm.sign τ : ℤ) : K) *
      signedCompletion D is (place (place 0 first B 1) i C τ) =
        2 * (d : K) * (-1 : K) ^ ((p + 1) / 2 + 1) *
          B.det * C.det * ∏ j ∈ is.toFinset, (D j).det := by
  have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
  have hc : B.det * (B⁻¹ * C).det = C.det := by
    rw [← Matrix.det_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul]
  calc
    _ = ((∏ j ∈ is.toFinset, (D j).det) * B.det ^ 2) *
        ∑ S ∈ M, ∑ τ ∈ fiber S U, ((Perm.sign τ : ℤ) : K) *
          potential is (place (place 0 first 1 1) i (B⁻¹ * C) τ) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [signedCompletion_eq D is hi, potential_two_rows first i is hi hl B C hB]
      ring
    _ = _ := by
      rw [placement_identity first i is hd hM hU
        (signed_pair_images hp hp2 hn first i is hd hl hD), ← hc, pow_succ (-1 : K)]
      ring

/-- A perfect matching gives the degree-one identity. -/
theorem matching_identity (hp : p.Prime) (hp2 : 2 < p) (hn : Fintype.card ι = p + 1)
    (first i : ι) (is : List ι) (hd : (first :: i :: is).Nodup)
    (hl : is.length + 2 = Fintype.card ι)
    (hD : DriskoCongruence (first :: i :: is) p)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (D : ι → Matrix ι ι K)
    {M : Finset (Finset ι)} (hM : Matching M) {U : Finset ι} (hU : U.card = 2) :
    ∑ S ∈ M, ∑ τ ∈ fiber S U, ((Perm.sign τ : ℤ) : K) *
      signedCompletion D is (place (place 0 first B 1) i C τ) =
        2 * (-1 : K) ^ ((p + 1) / 2 + 1) *
          B.det * C.det * ∏ j ∈ is.toFinset, (D j).det := by
  simpa only [Nat.cast_one, mul_one] using
    determinant_identity hp hp2 hn first i is hd hl hD B C hB D hM hU

end
end RotaPairs

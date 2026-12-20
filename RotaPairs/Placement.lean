import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# From a signed completion sum to a sequential strategy

The matrix at table position `j` records the vectors already sent to column
`j` of the square.  Its matrix column `i` is the vector sent by row `i`.
Entries in rows still to come can have arbitrary initial values.

The score is the product of column determinants. The potential is the
signed sum of scores over placements of the remaining coordinate bases.
The change-of-basis rule is proved below by the adjugate formula.
-/

namespace RotaPairs

open Equiv Matrix

noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

section Ring

variable [CommRing K]

/-- A square with a vector in each cell, indexed first by the output column. -/
abbrev Table (ι K : Type*) := ι → Matrix ι ι K

/-- Send input vector `σ j` of basis `B` to column `j` of row `i`. -/
def place (A : Table ι K) (i : ι) (B : Matrix ι ι K) (σ : Perm ι) : Table ι K :=
  fun j => (A j).updateCol i (fun r => B r (σ j))

omit [Fintype ι] [CommRing K] in
theorem place_here (A : Table ι K) (i : ι) (B : Matrix ι ι K) (σ : Perm ι) (j r : ι) :
    place A i B σ j r i = B r (σ j) := by
  simp [place]

omit [Fintype ι] [CommRing K] in
theorem place_elsewhere (A : Table ι K) {i k : ι} (h : k ≠ i)
    (B : Matrix ι ι K) (σ : Perm ι) (j r : ι) :
    place A i B σ j r k = A j r k := by
  exact Matrix.updateCol_ne h

/-- Over a field, the product is nonzero exactly when all columns are bases. -/
def score (A : Table ι K) : K := ∏ j, (A j).det

/-- Sum over all placements in a single row, with the permutation sign. -/
def signedStep (i : ι) (B : Matrix ι ι K) (f : Table ι K → K) (A : Table ι K) : K :=
  ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : K) * f (place A i B σ)

/-- Complete all pending rows with coordinate bases in every possible way. -/
def potential : List ι → Table ι K → K :=
  List.foldr (fun i f => signedStep i 1 f) score

theorem potential_nil : potential ([] : List ι) = (score : Table ι K → K) := rfl

theorem potential_cons (i : ι) (is : List ι) :
    potential (i :: is) = signedStep i (1 : Matrix ι ι K) (potential is) := rfl

/-- Each placement is chosen after seeing this input but before the next one.
Only the listed rows may be filled. -/
def Wins : List ι → Table ι K → Prop :=
  List.foldr (fun i win A => ∀ B : Matrix ι ι K, B.det ≠ 0 →
    ∃ σ : Perm ι, win (place A i B σ)) (fun A => ∀ j, (A j).det ≠ 0)

omit [Fintype ι] [CommRing K] in
theorem place_comm (A : Table ι K) {i k : ι} (h : i ≠ k)
    (B C : Matrix ι ι K) (σ τ : Perm ι) :
    place (place A i B σ) k C τ = place (place A k C τ) i B σ := by
  funext j
  exact Matrix.updateCol_comm (A j) h _ _

theorem signedStep_comm {i k : ι} (h : i ≠ k) (B C : Matrix ι ι K)
    (f : Table ι K → K) (A : Table ι K) :
    signedStep i B (signedStep k C f) A = signedStep k C (signedStep i B f) A := by
  simp only [signedStep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  rw [place_comm A h B C σ τ, mul_left_comm]

/-- The row of cofactors for each output column gives its linear form. -/
def cofactorTable (A : Table ι K) (i : ι) : Matrix ι ι K :=
  Matrix.of fun j r => (A j).adjugate i r

theorem det_place (A : Table ι K) (i : ι) (B : Matrix ι ι K) (σ : Perm ι) (j : ι) :
    (place A i B σ j).det = (cofactorTable A i * B) j (σ j) := by
  unfold place
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- Alternation of the terminal score summed over one row. -/
theorem signedStep_score (i : ι) (B : Matrix ι ι K) (A : Table ι K) :
    signedStep i B score A = (cofactorTable A i * B).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [signedStep, score, det_place, transpose_apply]

/-- Replacing the next coordinate basis with an actual basis scales the
signed sum by its determinant. Distinct slots commute, so this remains
true in the presence of all the later sums. -/
theorem signedStep_potential (i : ι) (B : Matrix ι ι K) (is : List ι)
    (hi : i ∉ is) (A : Table ι K) :
    signedStep i B (potential is) A = B.det * potential (i :: is) A := by
  induction is generalizing A with
  | nil =>
    simp only [potential_cons, potential_nil, signedStep_score, Matrix.det_mul, mul_one]
    exact mul_comm _ _
  | cons k ks ih =>
    obtain ⟨hik, hiks⟩ : i ≠ k ∧ i ∉ ks := by simpa only [List.mem_cons, not_or] using hi
    rw [potential_cons, potential_cons, potential_cons, signedStep_comm hik B, signedStep_comm hik 1]
    unfold signedStep
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    have hs := ih hiks (place A k 1 τ)
    rw [potential_cons] at hs
    unfold signedStep at hs
    rw [hs, mul_left_comm]

/-- From a nonzero signed sum, select an admissible nonzero summand. -/
theorem exists_nonzero_placement (legal : Finset (Perm ι)) (f : Perm ι → K)
    (h : (∑ σ ∈ legal, ((Perm.sign σ : ℤ) : K) * f σ) ≠ 0) :
    ∃ σ ∈ legal, f σ ≠ 0 := by
  by_contra! hzero
  apply h
  exact Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, mul_zero]

end Ring

variable [Field K]

/-- An incoming basis admits a placement keeping the potential nonzero. -/
theorem choose_placement (i : ι) (is : List ι) (hi : i ∉ is) (A : Table ι K)
    (h : potential (i :: is) A ≠ 0) (B : Matrix ι ι K) (hB : B.det ≠ 0) :
    ∃ σ : Perm ι, potential is (place A i B σ) ≠ 0 := by
  have hn : signedStep i B (potential is) A ≠ 0 := by
    rw [signedStep_potential i B is hi]
    exact mul_ne_zero hB h
  obtain ⟨σ, _, hσ⟩ := exists_nonzero_placement Finset.univ
    (fun σ => potential is (place A i B σ)) hn
  exact ⟨σ, hσ⟩

/-- A nonzero sum with coordinate future rows guarantees successive placements
against any sequence of nonsingular input matrices. -/
theorem wins_of_potential (is : List ι) (A : Table ι K) (hd : is.Nodup)
    (h : potential is A ≠ 0) : Wins is A := by
  induction is generalizing A with
  | nil =>
    intro j hzero
    exact h (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
  | cons i is ih =>
    obtain ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    intro B hB
    obtain ⟨σ, hσ⟩ := choose_placement i is hi A h B hB
    exact ⟨σ, ih _ hd' hσ⟩

/-- For a restricted current row (in particular the second row in the
pair identity), use the actual arriving matrix in the restricted sum.
The legal set can be chosen after seeing it. -/
theorem wins_of_restricted_sum (i : ι) (is : List ι) (hd : (i :: is).Nodup)
    (A : Table ι K) (B : Matrix ι ι K) (legal : Finset (Perm ι))
    (h : (∑ σ ∈ legal, ((Perm.sign σ : ℤ) : K) * potential is (place A i B σ)) ≠ 0) :
    ∃ σ ∈ legal, Wins is (place A i B σ) := by
  obtain ⟨σ, hlegal, hσ⟩ := exists_nonzero_placement legal
    (fun σ => potential is (place A i B σ)) h
  exact ⟨σ, hlegal, wins_of_potential is _ (List.nodup_cons.mp hd).2 hσ⟩

/-- Placements sending the marked labels to a member of the prescribed family.
The family can be any set of blocks, including the pairs of a perfect matching. -/
def legalPlacements (blocks : Finset (Finset ι)) (marked : Finset ι) : Finset (Perm ι) :=
  Finset.univ.filter fun σ => ∃ s ∈ blocks, s.image σ = marked

/-- The first basis is fixed in its given order. A restricted determinant
identity evaluated at the two arriving bases and coordinate future bases
suffices for the sequential conclusion. Only the identity and nonvanishing of
its scalar are hypotheses about the signed sum. -/
theorem wins_of_pair_identity (r s : ι) (is : List ι) (hd : (r :: s :: is).Nodup)
    (B C : Matrix ι ι K) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (blocks : Finset (Finset ι)) (marked : Finset ι) (u : K) (hu : u ≠ 0)
    (h : (∑ σ ∈ legalPlacements blocks marked,
      ((Perm.sign σ : ℤ) : K) * potential is (place (place 0 r B 1) s C σ)) =
      u * B.det * C.det) :
    ∃ σ : Perm ι, (∃ t ∈ blocks, t.image σ = marked) ∧
      Wins is (place (place 0 r B 1) s C σ) := by
  obtain ⟨σ, hlegal, hwin⟩ := wins_of_restricted_sum s is (List.nodup_cons.mp hd).2
    (place 0 r B 1) C (legalPlacements blocks marked) (by
      rw [h]
      exact mul_ne_zero (mul_ne_zero hu hB) hC)
  exact ⟨σ, (Finset.mem_filter.mp hlegal).2, hwin⟩

end
end RotaPairs

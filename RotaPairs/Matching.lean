import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
Regular families of column pairs for the second row. Here the weights are abstract.
The sum over a fibre is the sum over placements sending a particular
column pair to the pair of marked labels.
-/

namespace RotaPairs
open Equiv Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Every column belongs to exactly `d` blocks, and every block is a pair. -/
structure Regular (M : Finset (Finset ι)) (d : ℕ) : Prop where
  pairs : ∀ S ∈ M, S.card = 2
  degree : ∀ j : ι, (M.filter fun S => j ∈ S).card = d

/-- A perfect matching is the degree-one case. -/
abbrev Matching (M : Finset (Finset ι)) := Regular M 1

/-- Placements carrying the two columns in S to the two labels in U. -/
def fiber (S U : Finset ι) : Finset (Perm ι) :=
  univ.filter fun τ => S.map τ.toEmbedding = U

omit [Fintype ι] in
theorem matching_count {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d) (T : Finset ι) :
    ∑ S ∈ M, (S ∩ T).card = T.card * d := by
  calc
    _ = ∑ S ∈ M, ∑ j ∈ T, if j ∈ S then 1 else 0 := by
      apply sum_congr rfl
      intro S _
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      simp only [sum_boole, hM.degree, Nat.cast_id, sum_const, smul_eq_mul]

/-- A relabelling of the symbols changes only the target of the fibre. -/
theorem relabel (wgt : Perm ι → K) (S U : Finset ι) (ρ : Perm ι) :
    ∑ τ ∈ fiber S U, wgt (ρ * τ) = ∑ π ∈ fiber S (U.map ρ.toEmbedding), wgt π := by
  unfold fiber
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.mulLeft ρ)
    (fun π : Perm ι => if S.map π.toEmbedding = U.map ρ.toEmbedding then wgt π else 0)]
  apply sum_congr rfl
  intro τ _
  have hm : S.map (ρ * τ).toEmbedding = (S.map τ.toEmbedding).map ρ.toEmbedding := by
    rw [map_map]
    rfl
  change _ = if S.map (ρ * τ).toEmbedding = U.map ρ.toEmbedding then wgt (ρ * τ) else 0
  simp only [hm, Finset.map_inj]

theorem matching_sum {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d)
    {U : Finset ι} (hU : U.card = 2) {wgt : Perm ι → K} {c : K}
    (hw : ∀ S T : Finset ι, S.card = 2 → T.card = 2 →
      ∑ π ∈ fiber S T, wgt π = c * (S ∩ T).card) (ρ : Perm ι) :
    ∑ S ∈ M, ∑ τ ∈ fiber S U, wgt (ρ * τ) = 2 * d * c := by
  have ht : (U.map ρ.toEmbedding).card = 2 := by rw [card_map, hU]
  calc
    _ = ∑ S ∈ M, c * ((S ∩ U.map ρ.toEmbedding).card : K) := by
      apply sum_congr rfl
      intro S hS
      rw [relabel, hw S _ (hM.pairs S hS) ht]
    _ = _ := by
      rw [← mul_sum, ← Nat.cast_sum, matching_count hM, ht, Nat.cast_mul,
        Nat.cast_ofNat, mul_comm]

/-- A regular pair restriction turns the convolution into a determinant. -/
theorem restricted_det {M : Finset (Finset ι)} {d : ℕ} (hM : Regular M d)
    {U : Finset ι} (hU : U.card = 2) {wgt : Perm ι → K} {c : K}
    (hw : ∀ S T : Finset ι, S.card = 2 → T.card = 2 →
      ∑ π ∈ fiber S T, wgt π = c * (S ∩ T).card)
    (B : Matrix ι ι K) (F : Perm ι → K)
    (hexp : ∀ τ, F τ = ∑ ρ : Perm ι, (((Perm.sign ρ : ℤ) : K) *
      ∏ k, B (ρ k) k) * wgt (ρ * τ)) :
    ∑ S ∈ M, ∑ τ ∈ fiber S U, F τ = B.det * (2 * d * c) := by
  simp_rw [hexp]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  rw [sum_comm, Matrix.det_apply', sum_mul]
  apply sum_congr rfl
  intro ρ _
  simp_rw [← mul_sum]
  rw [matching_sum hM hU hw]

end
end RotaPairs

import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

open scoped CStarAlgebra
open CStarMatrix
noncomputable section
namespace MatrixConvolution.Compression

variable {A I : Type*} [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  [Fintype I]

/-- Summation over the two matrix indices. -/
def total : CStarMatrix I I A →ₗ[ℂ] A where
  toFun M := ∑ i, ∑ j, M i j
  map_add' M N := by simp [Finset.sum_add_distrib]
  map_smul' c M := by simp [Finset.smul_sum]

omit [PartialOrder A] [StarOrderedRing A] in
theorem total_apply (M : CStarMatrix I I A) : total M = ∑ i, ∑ j, M i j := rfl

omit [PartialOrder A] [StarOrderedRing A] [Fintype I] in
theorem sum_entries {L : Type*} (s : Finset L) (f : L → CStarMatrix I I A) (i j : I) :
    (∑ l ∈ s, f l) i j = ∑ l ∈ s, f l i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih => simp [hl,ih]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem reverse4 {K : Type*} [Fintype K] (f : I → I → K → I → A) :
    ∑ i, ∑ j, ∑ p, ∑ k, f i j p k = ∑ k, ∑ p, ∑ j, ∑ i, f i j p k := by
  calc
    _ = ∑ j, ∑ i, ∑ p, ∑ k, f i j p k := Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ i, ∑ k, f i j p k := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ k, ∑ i, f i j p k := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ j, ∑ k, ∑ i, f i j p k := Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ j, ∑ i, f i j p k := by
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- At every amplification level, summing entries of the inner matrices
carries a Gram matrix to a finite sum of Gram matrices. -/
theorem total_nonneg {K : Type*} [Fintype K]
    (M : CStarMatrix K K (CStarMatrix I I A)) (hm : 0 ≤ M) :
    0 ≤ M.map total := by
  obtain ⟨N,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm
  let R (i : I) : CStarMatrix K K A := fun a b ↦ ∑ j, N a b i j
  have he : (star N * N).map total = ∑ i, star (R i) * R i := by
    apply CStarMatrix.ext
    intro a b
    simp only [map_apply, total_apply, mul_apply, star_apply, sum_entries, R, star_sum,
      Finset.sum_mul, Finset.mul_sum]
    exact reverse4 (fun i j p k ↦ star (N p a k i) * N p b k j)
  rw [he]
  exact Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _

end MatrixConvolution.Compression

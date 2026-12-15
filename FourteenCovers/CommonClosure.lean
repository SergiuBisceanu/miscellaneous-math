import FourteenCovers.OrbitKernel
import FourteenCovers.ArithmeticScalar
import FourteenCovers.ArithmeticAverage
import FourteenCovers.ArithmeticCore
import FourteenCovers.SquareTest
import FourteenCovers.KleinArithmetic

/-! The common marked monodromy of all nonresidual spheres. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic
open Lifting Coset Square
noncomputable section
attribute [local instance] Coset.rotation_normal

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
  (H : Subgroup (GroupAt hp hn))

theorem common_kernel :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 → ¬ (F hp hn).P 1 ≤ H →
      H.normalCore = (F hp hn).P 2 := by
  letI := finite_group hp hn
  intro hg hnres
  have he := ((arithmetic_iff hp hn H).mp hg).2.resolve_left hnres
  obtain ⟨S,w,hw,sep,eq,_⟩ := (pattern hp hn H).signed_subset.mp ((signed_iff hp hn H).mp he)
  apply sphere_core hp hn H hg
  intro v hv
  by_contra h
  obtain ⟨a,b,ha,havg⟩ := orbit_average hp hn v h
  apply detects hp hn S sep ⟨w,hw⟩ (ad_t hp hn) v _ a b ha havg
  intro g
  apply LinearMap.mem_ker.mp
  rw [← eq]
  exact hv g

theorem common_closure :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 → ¬ (F hp hn).P 1 ≤ H →
      Nat.card (perm H).range = 60 * p^6 ∧
      ∃ e : (perm H).range ≃* Voltage.monodromy p,
        ∀ w : FlagTable.Word, (e ((perm H).rangeRestrict (marked hp hn (letters w)))).val =
          FlagTable.perm p w := by
  letI := finite_group hp hn
  intro hg hnres
  have h := common_kernel hp hn H hg hnres
  refine ⟨core_order hp hn H h,coreMonodromy hp hn H h,?_⟩
  intro w
  rw [coreMonodromy_apply,squareMap_word]

theorem common_relations :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 → ¬ (F hp hn).P 1 ≤ H →
      ∀ (L : Lifts p) (w : FlagTable.Word),
        perm H (marked hp hn (letters w)) = 1 ↔ L.scalar (CyclotomicSquare.level p) (L.word w) := by
  letI := finite_group hp hn
  intro hg hnres L w
  rw [← MonoidHom.mem_ker,perm_ker,common_kernel hp hn H hg hnres]
  exact (level_test hp hn (by decide : 1 ≤ 2) hn L w).symm

end
end FourteenCovers.CyclotomicSquare.Arithmetic

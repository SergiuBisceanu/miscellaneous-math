import FourteenCovers.WholeIdeal
import FourteenCovers.ProjectiveLevels

/-! Specialize the whole-ideal theorem to degree 420. The last two
lines ask the kernel for the axioms of the uniform results. -/

open FourteenCovers FourteenCovers.CyclotomicSquare
open scoped Classical

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example : Fintype.card (Voltage.Sheet 7) = 420 ∧
    Fintype.card (Voltage.monodromy 7) = 7058940 ∧
    (standard 7).scalar (level 7) ((standard 7).T ^ 35) ∧
    ¬ (standard 7).scalar (level 7) ((standard 7).T ^ 5) ∧
    ∃ J : Ideal (RealOrder 7), J.IsPrime ∧ realPrime 7 ≤ J ∧
      (standard 7).scalar J ((standard 7).T ^ 5) ∧ ¬ (standard 7).scalar J (standard 7).T := by
  have H := whole (by decide : 5 < 7) (standard 7)
  obtain ⟨J,hJ,hj⟩ := H.prime_exists
  exact ⟨H.passport.1, H.cardinal, (H.periods _).2.2.mpr (by decide),
    fun h => (by decide : ¬ 5*7 ∣ 5) ((H.periods _).2.2.mp h),
    J,hJ,hj,(H.residue J hJ hj 5).mpr (by decide),
    fun h => (by decide : ¬ 5 ∣ 1) ((H.residue J hJ hj 1).mp (by rwa [pow_one]))⟩

#print axioms FourteenCovers.CyclotomicSquare.unbounded
#print axioms FourteenCovers.Congruence.projective_levels

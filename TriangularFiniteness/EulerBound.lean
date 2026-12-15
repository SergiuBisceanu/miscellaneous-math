import TriangularFiniteness.OrbitQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
## Euler's inequality for a transitive triple

Write V for the rational functions on the letters and O for the direct
sum of the three spaces of functions on cycles. We use a complex
`O × V → V³ → V`. The two end defects are at most one by transitivity.
The first map adds a function on cycles to a function transported by
the successive partial products. The second sums three differences,
so the product relation makes their composite zero.
-/

namespace TriangularFiniteness.ProductAction
noncomputable section
namespace Euler

variable {G : Type} [Group G] (A : Action G) (t : Fin 3 → G)

abbrev Letters := Fin A.n → ℚ

abbrev Cycles (i : Fin 3) :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers (A.act (t i))) (Fin A.n))

abbrev Values := (i : Fin 3) → Cycles A t i → ℚ

def cycle (i : Fin 3) (x : Fin A.n) : Cycles A t i := Quotient.mk _ x

theorem cycle_step (i : Fin 3) (x : Fin A.n) :
    cycle A t i (A.act (t i) x) = cycle A t i x := by
  apply Quotient.sound
  exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨A.act (t i), Subgroup.mem_zpowers _⟩, rfl⟩)

def partialProduct : Fin 3 → G := ![1, t 0, t 0 * t 1]

def assemble : (Values A t × Letters A) →ₗ[ℚ] (Fin 3 → Letters A) where
  toFun w i x := w.1 i (cycle A t i x) + w.2 (A.act (partialProduct t i) x)
  map_add' u v := by
    funext i x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  map_smul' c w := by
    funext i x
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add]

def boundary : (Fin 3 → Letters A) →ₗ[ℚ] Letters A where
  toFun u x := ∑ i, (u i (A.act (t i) x) - u i x)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    abel
  map_smul' c u := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_sub]

theorem complex (h : t 0 * t 1 * t 2 = 1) :
    LinearMap.range (assemble A t) ≤ LinearMap.ker (boundary A t) := by
  rintro _ ⟨u, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext x
  have hh : A.act (t 0) (A.act (t 1) (A.act (t 2) x)) = x := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, h, map_one]
    rfl
  simp [assemble, boundary, Fin.sum_univ_three, cycle_step, partialProduct, hh]
  abel

theorem constant (gen : Subgroup.closure (Set.range t) = ⊤)
    (f : Fin A.n → ℚ) (hf : ∀ i x, f (A.act (t i) x) = f x)
    (x y : Fin A.n) : f y = f x := by
  obtain ⟨g,rfl⟩ := A.trans x y
  have hg : g ∈ Subgroup.closure (Set.range t) := gen.symm ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one => simp
  | mul_left g hg j _ ih =>
    obtain ⟨i,rfl⟩ := hg
    rw [map_mul, Equiv.Perm.mul_apply, hf, ih]
  | inv_mul_cancel g hg j _ ih =>
    obtain ⟨i,rfl⟩ := hg
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hf i, Equiv.Perm.apply_inv_self, ih]

/-- In a relation among the columns of the first map the transported
function is fixed by all three generators. One value determines it,
and it in turn determines all three functions on cycles. -/
theorem first_kernel (gen : Subgroup.closure (Set.range t) = ⊤) :
    Module.finrank ℚ (LinearMap.ker (assemble A t)) ≤ 1 := by
  let p : Fin A.n := ⟨0,A.pos⟩
  let e : LinearMap.ker (assemble A t) →ₗ[ℚ] ℚ := {
    toFun w := w.val.2 p
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [← Module.finrank_self ℚ]
  apply LinearMap.finrank_le_finrank_of_injective (f := e)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change w.val.2 p = 0 at hw
  have he (i : Fin 3) (x : Fin A.n) :
      w.val.1 i (cycle A t i x) + w.val.2 (A.act (partialProduct t i) x) = 0 :=
    congrFun (congrFun (LinearMap.mem_ker.mp w.property) i) x
  have step (i : Fin 3) (x : Fin A.n) :
      w.val.2 (A.act (partialProduct t i) (A.act (t i) x)) =
        w.val.2 (A.act (partialProduct t i) x) := by
    have hh := he i (A.act (t i) x)
    rw [cycle_step] at hh
    exact add_left_cancel (hh.trans (he i x).symm)
  have h₀ (x) : w.val.2 (A.act (t 0) x) = w.val.2 x := by
    simpa [partialProduct] using step 0 x
  have h₁ (x) : w.val.2 (A.act (t 1) x) = w.val.2 x := by
    simpa [partialProduct,h₀] using step 1 x
  have h₂ (x) : w.val.2 (A.act (t 2) x) = w.val.2 x := by
    simpa [partialProduct,h₀,h₁] using step 2 x
  have hz (x) : w.val.2 x = 0 := by
    rw [constant A t gen w.val.2 (by intro i; fin_cases i <;> assumption) p x, hw]
  apply Subtype.ext
  apply Prod.ext
  · funext i y
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    have hx := he i x
    rw [hz, add_zero] at hx
    exact hx
  · exact funext hz

def point (x : Fin A.n) : Letters A := Pi.single x 1

/-- Each generator difference of point masses occurs in the image. -/
theorem point_difference (i : Fin 3) (x : Fin A.n) :
    boundary A t (Pi.single i (point A (A.act (t i) x))) =
      point A x - point A (A.act (t i) x) := by
  funext y
  let u : Fin 3 → Letters A := Pi.single i (point A (A.act (t i) x))
  change (∑ j, (u j (A.act (t j) y) - u j y)) = _
  unfold u
  rw [Finset.sum_eq_single i]
  · simp [point, Pi.single_apply]
  · intro j _ hj
    simp [hj]
  · simp

/-- A functional annihilating the last image has equal values on
every pair of point masses, so the cokernel has dimension at most one. -/
theorem last_kernel (gen : Subgroup.closure (Set.range t) = ⊤) :
    Module.finrank ℚ (LinearMap.ker (boundary A t).dualMap) ≤ 1 := by
  let p : Fin A.n := ⟨0,A.pos⟩
  let e : LinearMap.ker (boundary A t).dualMap →ₗ[ℚ] ℚ := {
    toFun f := f.val (point A p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [← Module.finrank_self ℚ]
  apply LinearMap.finrank_le_finrank_of_injective (f := e)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  change f.val (point A p) = 0 at hf
  have hi (i : Fin 3) (x : Fin A.n) : f.val (point A (A.act (t i) x)) = f.val (point A x) := by
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub, ← point_difference A t i x,
      ← LinearMap.dualMap_apply, LinearMap.mem_ker.mp f.property]
    rfl
  apply Subtype.ext
  apply (Pi.basisFun ℚ (Fin A.n)).ext
  intro x
  rw [Pi.basisFun_apply]
  exact (constant A t gen (fun y => f.val (point A y)) hi p x).trans hf

theorem values_dimension : Module.finrank ℚ (Values A t) = ∑ i, Nat.card (Cycles A t i) := by
  letI (i : Fin 3) := Fintype.ofFinite (Cycles A t i)
  unfold Values
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem letters_dimension : Module.finrank ℚ (Letters A) = A.n := by
  simp [Letters]

theorem middle_dimension : Module.finrank ℚ (Fin 3 → Letters A) = 3 * A.n := by
  rw [Module.finrank_pi_fintype]
  simp

end Euler

open Euler in
/-- The sum of the numbers of cycles of three permutations of product
one is at most the degree plus two when they act transitively. -/
theorem euler_bound {G : Type} [Group G] (A : Action G) (t : Fin 3 → G)
    (h : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤) :
    (∑ i, Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (A.act (t i))) (Fin A.n)))) ≤
      A.n + 2 := by
  change (∑ i, Nat.card (Cycles A t i)) ≤ A.n + 2
  have he := Submodule.finrank_mono (complex A t h)
  have h₀ := first_kernel A t gen
  have h₁ := last_kernel A t gen
  have ha := LinearMap.finrank_range_add_finrank_ker (assemble A t)
  have hb := LinearMap.finrank_range_add_finrank_ker (boundary A t)
  have hd := LinearMap.finrank_range_add_finrank_ker (boundary A t).dualMap
  rw [Module.finrank_prod, values_dimension, letters_dimension] at ha
  rw [middle_dimension] at hb
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    letters_dimension] at hd
  omega

end
end TriangularFiniteness.ProductAction

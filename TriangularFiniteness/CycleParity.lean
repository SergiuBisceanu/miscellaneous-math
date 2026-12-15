import TriangularFiniteness.GlobalCycles
import Mathlib.Data.ZMod.QuotientGroup

/-! Two interpretations of the reciprocal-period sum. The cyclic orbits
    include all one-point orbits, whereas mathlib's cycle type records
    only the other cycles. The latter description gives parity via sign. -/
namespace TriangularFiniteness
open Equiv.Perm MulAction Subgroup Finset
open scoped Classical

variable {n : ℕ}

private theorem sum_one_cycle (a : Equiv.Perm (Fin n)) (x : Fin n) (s : Finset (Fin n))
    (h : ∀ y, y ∈ s ↔ y ∈ orbit (zpowers a) x) :
    ∑ y ∈ s, 1 / (Function.minimalPeriod a y : ℝ) = 1 := by
  have he : (s : Set (Fin n)) = orbit (zpowers a) x := Set.ext h
  have hp (y) (hy : y ∈ s) : Function.minimalPeriod a y = s.card := by
    have hh : orbit (zpowers a) y = (s : Set (Fin n)) :=
      (orbit_eq_iff.mpr ((h y).mp hy)).trans he.symm
    rw [show Function.minimalPeriod a y = Fintype.card (orbit (zpowers a) y) from
      MulAction.minimalPeriod_eq_card a y, ← Nat.card_eq_fintype_card,hh]
    simp
  have hs : 0 < (s.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨x,(h x).mpr (mem_orbit_self _)⟩
  calc
    _ = ∑ _y ∈ s, 1 / (s.card : ℝ) := sum_congr rfl (fun y hy => by rw [hp y hy])
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hs.ne']

/-- Each cyclic orbit contributes one, including fixed letters. -/
theorem cycle_orbits (a : Equiv.Perm (Fin n)) :
    cycleCount a = (Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers a) (Fin n))) : ℝ) := by
  let S := orbitRel (zpowers a) (Fin n)
  letI : Fintype (Quotient S) := Fintype.ofFinite _
  unfold cycleCount
  rw [← sum_fiberwise univ (Quotient.mk S)]
  calc
    _ = ∑ _x : Quotient S, (1 : ℝ) := by
      apply sum_congr rfl
      intro q _
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      apply sum_one_cycle a x
      intro y
      simp only [mem_filter,mem_univ,true_and,Quotient.eq]
      exact orbitRel_apply
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

private theorem factor_sum (a : Equiv.Perm (Fin n)) :
    ∑ x ∈ a.support, 1 / (Function.minimalPeriod a x : ℝ) = (a.cycleType.card : ℝ) := by
  have ht (x) (hx : x ∈ a.support) : a.cycleOf x ∈ a.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr hx
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ = ∑ _c ∈ a.cycleFactorsFinset, (1 : ℝ) := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hm : a x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le hc hx)
      apply sum_one_cycle a x
      intro y
      rw [mem_filter,eq_comm,eq_cycleOf_of_mem_cycleFactorsFinset_iff a c hc y,
        and_iff_right_of_imp (fun h => mem_cycleFactorsFinset_support_le hc h),
        cycle_is_cycleOf hx hc,mem_support_cycleOf_iff' hm]
      constructor
      · rintro ⟨k,hk⟩
        exact mem_orbit_iff.mpr ⟨⟨a^k,mem_zpowers_iff.mpr ⟨k,rfl⟩⟩,hk⟩
      intro hy
      obtain ⟨⟨g,hg⟩,he⟩ := mem_orbit_iff.mp hy
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg
      exact ⟨k,he⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,cycleType_def,Multiset.card_map]; rfl

theorem cycle_count_type (a : Equiv.Perm (Fin n)) :
    cycleCount a = (n : ℝ) - a.cycleType.sum + a.cycleType.card := by
  have hs : ∑ x ∈ a.supportᶜ, 1 / (Function.minimalPeriod a x : ℝ) = (a.supportᶜ.card : ℝ) := by
    calc
      _ = ∑ _x ∈ a.supportᶜ, (1 : ℝ) := by
        apply sum_congr rfl
        intro x hx
        have h : Function.IsFixedPt a x := notMem_support.mp (mem_compl.mp hx)
        rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h,Nat.cast_one,div_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
  rw [cycleCount,← sum_add_sum_compl a.support,factor_sum,hs,sum_cycleType]
  have hc : (a.supportᶜ.card : ℝ) + a.support.card = n := by
    exact_mod_cast (card_compl_add_card a.support).trans (Fintype.card_fin n)
  linarith

/-- The product-one condition makes the total index even. No transitivity
    assumption is needed for parity, so the integer can be negative. -/
theorem cycle_parity (a b c : Equiv.Perm (Fin n)) (h : a*b*c=1) :
    ∃ k : ℤ, (n : ℝ) + 2 - (cycleCount a + cycleCount b + cycleCount c) = 2 * (k : ℝ) := by
  have hh := congrArg Equiv.Perm.sign h
  rw [map_mul,map_mul,map_one,sign_of_cycleType,sign_of_cycleType,sign_of_cycleType,
    ← pow_add,← pow_add] at hh
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨m,hm⟩ := (neg_one_pow_eq_one_iff_even hne).mp hh
  refine ⟨1 - (n : ℤ) + m - (a.cycleType.card + b.cycleType.card + c.cycleType.card : ℕ),?_⟩
  rw [cycle_count_type,cycle_count_type,cycle_count_type]
  have he := congrArg (Nat.cast : ℕ → ℝ) hm
  push_cast at he ⊢
  linarith

end TriangularFiniteness

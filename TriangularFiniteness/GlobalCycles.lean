import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Cycle counts in the three-branch Riemann–Hurwitz formula. A letter on a
cycle of length l contributes 1/l to the cycle count, including fixed letters.
All counts here are unnormalized.
-/

open Finset
noncomputable section
namespace TriangularFiniteness

variable {n b : ℕ}

def fixedCount (t : Equiv.Perm (Fin n)) (a : ℕ) : ℝ :=
  ∑ x, if (t ^ a) x = x then 1 else 0

def cycleCount (t : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x, 1 / (Function.minimalPeriod t x : ℝ)

private theorem period_dvd_iff (t : Equiv.Perm (Fin n)) (x : Fin n) (a : ℕ) :
    Function.minimalPeriod t x ∣ a ↔ (t ^ a) x = x := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]
  rfl

private theorem positive_period (t : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod t x :=
  Nat.pos_of_dvd_of_pos ((period_dvd_iff t x (orderOf t)).mpr (by rw [pow_orderOf_eq_one]; rfl))
    (orderOf_pos t)

theorem cycle_lower (t : Equiv.Perm (Fin n)) (hb : 0 < b) (h : t ^ b = 1) :
    (n : ℝ) * (1 / (b : ℝ)) ≤ cycleCount t := by
  calc
    _ = ∑ _x : Fin n, 1 / (b : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      exact one_div_le_one_div_of_le (by exact_mod_cast positive_period t x)
        (by exact_mod_cast Nat.le_of_dvd hb ((period_dvd_iff t x b).mpr (by rw [h]; rfl)))

/-- The nonnegative multiples of a period below b include the first
    (b−1)/l + 1 multiples, starting with zero. -/
private theorem count_multiples (t : Equiv.Perm (Fin n)) (x : Fin n) (hb : 0 < b) :
    (b : ℝ) * (1 / (Function.minimalPeriod t x : ℝ)) ≤
      ∑ a ∈ range b, if (t ^ a) x = x then (1 : ℝ) else 0 := by
  let l := Function.minimalPeriod t x
  have hl : 0 < l := positive_period t x
  let k := (b - 1) / l + 1
  have hbk : b ≤ l * k := by
    have := Nat.lt_mul_div_succ (b - 1) hl
    unfold k
    omega
  have hcard : k ≤ #{a ∈ range b | (t ^ a) x = x} := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i => l * i)
    · intro i hi
      have hi' : i ≤ (b - 1) / l := Nat.le_of_lt_succ (mem_range.mp hi)
      have := (Nat.mul_le_mul_left l hi').trans (Nat.mul_div_le (b - 1) l)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), (period_dvd_iff t x _).mp (dvd_mul_right l i)⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl h
  rw [sum_boole, mul_one_div, div_le_iff₀ (by exact_mod_cast hl : 0 < (l : ℝ)), mul_comm]
  exact_mod_cast hbk.trans (Nat.mul_le_mul_left l hcard)

/-- No order hypothesis on the window length b. -/
theorem cycles_le_average (t : Equiv.Perm (Fin n)) (hb : 0 < b) :
    (b : ℝ) * cycleCount t ≤ ∑ a ∈ range b, fixedCount t a := by
  unfold cycleCount fixedCount
  rw [mul_sum, sum_comm (s := range b)]
  exact sum_le_sum fun x _ => count_multiples t x hb

theorem cycle_upper (t : Equiv.Perm (Fin n)) (hb : 0 < b) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ a, 0 < a → a < b → fixedCount t a ≤ n * ε) :
    cycleCount t ≤ (n : ℝ) * (1 / (b : ℝ) + ε) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ hb'
  refine (cycles_le_average t hb).trans ?_
  calc
    _ ≤ ∑ a ∈ range b, ((if a = 0 then (n : ℝ) else 0) + n * ε) := by
      apply sum_le_sum
      intro a ha
      by_cases h0 : a = 0
      · subst a
        simp [fixedCount, mul_nonneg (Nat.cast_nonneg n) he]
      · rw [if_neg h0, zero_add]
        exact h a (Nat.pos_of_ne_zero h0) (mem_range.mp ha)
    _ = _ := by
      simp [sum_add_distrib, hb]
      field_simp

end TriangularFiniteness

namespace TriangularFiniteness

private def Gap (a b c : ℕ) : Prop :=
  let s := 1 / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ)
  s < 1 → s ≤ 23 / 24 ∨ (s = 41 / 42 ∧ a.Prime ∧ b.Prime ∧ c.Prime)

private theorem Gap.swap {a b c : ℕ} (h : Gap a b c) : Gap b a c := by
  unfold Gap at *
  rw [add_comm (1 / (b : ℝ)) (1 / (a : ℝ))]
  tauto

private theorem Gap.flip {a b c : ℕ} (h : Gap a b c) : Gap a c b := by
  unfold Gap at *
  rw [add_right_comm (1 / (a : ℝ)) (1 / (c : ℝ))]
  tauto

/-- Sorted signatures. Boundary cases (2,3,6), (2,4,4) and (3,3,3)
    are ruled out by the strict inequality. -/
private theorem sorted_gap {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Gap a b c := by
  have inv_le {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
      1 / (y : ℝ) ≤ 1 / (x : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)
  intro h
  by_cases ha2 : a = 2
  · subst a
    by_cases hb2 : b = 2
    · subst b
      norm_num at h
      linarith [show (0 : ℝ) ≤ 1 / (c : ℝ) by positivity]
    by_cases hb3 : b = 3
    · subst b
      have hc : 7 ≤ c := by
        by_contra! h6
        have := inv_le (x := c) (y := 6) (by omega) (by omega)
        norm_num at h this
        linarith
      by_cases hc7 : c = 7
      · subst c
        right
        exact ⟨by norm_num, by decide, by decide, by decide⟩
      left
      have := inv_le (x := 8) (y := c) (by decide) (by omega)
      norm_num at this ⊢
      linarith
    have hc : 5 ≤ c := by
      by_contra! h4
      have hb : b = 4 := by omega
      have hc : c = 4 := by omega
      norm_num [hb, hc] at h
    left
    have h1 := inv_le (x := 4) (y := b) (by decide) (by omega)
    have h2 := inv_le (by decide) hc
    norm_num at h1 h2 ⊢
    linarith
  have hc : 4 ≤ c := by
    by_contra! h3
    have ha' : a = 3 := by omega
    have hb' : b = 3 := by omega
    have hc' : c = 3 := by omega
    norm_num [ha', hb', hc'] at h
  left
  have h1 := inv_le (x := 3) (y := a) (by decide) (by omega)
  have h2 := inv_le (by omega) hab
  have h3 := inv_le (by decide) hc
  norm_num at h1 h2 h3 ⊢
  linarith

theorem defect_gap {b : Fin 3 → ℕ} (h : ∀ i, 2 ≤ b i)
    (hdef : (∑ i, 1 / (b i : ℝ)) < 1) :
    (∑ i, 1 / (b i : ℝ)) ≤ 23 / 24 ∨
    ((∑ i, 1 / (b i : ℝ)) = 41 / 42 ∧ ∀ i, (b i).Prime) := by
  have hg : Gap (b 0) (b 1) (b 2) := by
    rcases le_total (b 0) (b 1) with h01 | h10
    · rcases le_total (b 1) (b 2) with h12 | h21
      · exact sorted_gap (h 0) h01 h12
      rcases le_total (b 0) (b 2) with h02 | h20
      · exact (sorted_gap (h 0) h02 h21).flip
      exact (sorted_gap (h 2) h20 h01).swap.flip
    rcases le_total (b 0) (b 2) with h02 | h20
    · exact (sorted_gap (h 1) h10 h02).swap
    rcases le_total (b 1) (b 2) with h12 | h21
    · exact (sorted_gap (h 1) h12 h20).flip.swap
    exact (sorted_gap (h 2) h21 h10).swap.flip.swap
  rw [Fin.sum_univ_three] at hdef ⊢
  rcases hg hdef with h' | ⟨hs, h0, h1, h2⟩
  · exact Or.inl h'
  right
  refine ⟨hs, fun i => ?_⟩
  fin_cases i <;> assumption

end TriangularFiniteness

namespace TriangularFiniteness

open Equiv.Perm

variable {n : ℕ} (t : Equiv.Perm (Fin n))

private theorem period_of_cycle {c : Equiv.Perm (Fin n)} (hc : c ∈ t.cycleFactorsFinset)
    {x : Fin n} (hx : x ∈ c.support) :
    Function.minimalPeriod t x = c.support.card := by
  have hc' := (mem_cycleFactorsFinset_iff.mp hc).1
  have hd (a : ℕ) : Function.minimalPeriod t x ∣ a ↔ orderOf c ∣ a := by
    rw [period_dvd_iff, orderOf_dvd_iff_pow_eq_one, hc'.pow_eq_one_iff' (mem_support.mp hx),
      cycle_is_cycleOf hx hc, cycleOf_pow_apply_self]
  rw [← hc'.orderOf]
  exact Nat.dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)

private theorem sum_on_cycle {c : Equiv.Perm (Fin n)} (hc : c ∈ t.cycleFactorsFinset) :
    (∑ x ∈ t.support with t.cycleOf x = c, 1 / (Function.minimalPeriod t x : ℝ)) = 1 := by
  have hset : {x ∈ t.support | t.cycleOf x = c} = c.support := by
    ext x
    rw [mem_filter, eq_comm, eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc]
    exact and_iff_right_of_imp (fun h => mem_cycleFactorsFinset_support_le hc h)
  have hcpos : (0 : ℝ) < c.support.card := by
    exact_mod_cast card_pos.mpr (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  rw [hset]
  calc
    _ = ∑ _x ∈ c.support, 1 / (c.support.card : ℝ) := by
      exact sum_congr rfl fun x hx => by rw [period_of_cycle t hc hx]
    _ = _ := by simp [hcpos.ne']

/-- The reciprocal-period sum counts exactly the parts of the partition
    associated to the permutation, including its parts of size one. -/
theorem cycleCount_eq_card_parts :
    cycleCount t = (t.partition.parts.card : ℝ) := by
  have hmap : ∀ x ∈ t.support, t.cycleOf x ∈ t.cycleFactorsFinset :=
    fun _ h => cycleOf_mem_cycleFactorsFinset_iff.mpr h
  have hmoved : (∑ x ∈ t.support, 1 / (Function.minimalPeriod t x : ℝ)) =
      (t.cycleFactorsFinset.card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    calc
      _ = ∑ _c ∈ t.cycleFactorsFinset, (1 : ℝ) := sum_congr rfl fun _ hc => sum_on_cycle t hc
      _ = _ := by simp
  have hfixed : (∑ x ∈ t.supportᶜ, 1 / (Function.minimalPeriod t x : ℝ)) =
      (t.supportᶜ.card : ℝ) := by
    calc
      _ = ∑ _x ∈ t.supportᶜ, (1 : ℝ) := by
        apply sum_congr rfl
        intro x hx
        have hx' := notMem_support.mp (mem_compl.mp hx)
        have h1 := (period_dvd_iff t x 1).mpr (by simpa using hx')
        simp [Nat.eq_one_of_dvd_one h1]
      _ = _ := by simp
  rw [cycleCount, ← sum_add_sum_compl t.support, hmoved, hfixed, card_compl, parts_partition,
    Multiset.card_add, Multiset.card_replicate, cycleType_def, Multiset.card_map, Nat.cast_add]
  rfl

end TriangularFiniteness

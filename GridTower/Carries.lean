import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.Ring

/-!
# Repeated factors in a complete direct product

Index a sequence of possible factors by natural numbers. The old product
has at most one copy of each. A new copy of factor zero arrives. Each step
replaces two copies of the same factor by one copy of its successor.

This file proves the combinatorial part of the height calculation. The
identification of the successor with a wreath product and the number of
binary characters contributed by each factor are inputs to this model.
-/

namespace GridTower.Carries

/-- A distinguished factor of index `level` together with the as yet unused
factors of the original product. -/
structure State where
  level : ℕ
  stock : Finset ℕ

/-- Forget which factor arrived last. -/
def factors (x : State) : Multiset ℕ := x.level ::ₘ x.stock.val

def start (s : Finset ℕ) : State := ⟨0, s⟩

/-- Combine the unique equal pair if one is present. -/
def step (x : State) : State :=
  if x.level ∈ x.stock then ⟨x.level + 1, x.stock.erase x.level⟩ else x

theorem distinct_iff (x : State) : (factors x).Nodup ↔ x.level ∉ x.stock := by
  rw [factors, Multiset.nodup_cons, and_iff_left x.stock.nodup]
  rfl

/-- On the underlying multiset, one step removes both copies of the
repeated index and inserts exactly one copy of the next. -/
theorem step_pair {x : State} (h : ¬(factors x).Nodup) :
    ∃ m : Multiset ℕ, m.Nodup ∧ x.level ∉ m ∧
      factors x = x.level ::ₘ x.level ::ₘ m ∧
      factors (step x) = (x.level + 1) ::ₘ m := by
  have hx : x.level ∈ x.stock := not_not.mp ((distinct_iff x).not.mp h)
  refine ⟨(x.stock.erase x.level).val, (x.stock.erase x.level).nodup,
    Finset.notMem_erase _ _, ?_, ?_⟩
  · exact congrArg (Multiset.cons x.level) (Multiset.cons_erase
      (show x.level ∈ x.stock.val from hx)).symm
  · rw [step, if_pos hx]
    rfl

theorem step_fixed_iff (x : State) : step x = x ↔ (factors x).Nodup := by
  rw [distinct_iff]
  by_cases h : x.level ∈ x.stock
  · rw [step, if_pos h]
    exact iff_of_false (fun he => (Nat.succ_ne_self _) (congrArg State.level he))
      (fun hh => hh h)
  · rw [step, if_neg h]
    exact iff_of_true rfl h

/-- Even after forgetting the distinguished factor, every nonterminal
step changes the multiset. -/
theorem factors_fixed_iff (x : State) :
    factors (step x) = factors x ↔ (factors x).Nodup := by
  refine ⟨fun h => ?_, fun h => congrArg factors ((step_fixed_iff x).mpr h)⟩
  by_contra hn
  obtain ⟨m, _, _, h₁, h₂⟩ := step_pair hn
  rw [h₁, h₂] at h
  have e := congrArg Multiset.card h
  simp only [Multiset.card_cons] at e
  omega

/-- Index of the first factor absent from the old product. -/
def gap (s : Finset ℕ) : ℕ := Nat.find s.exists_notMem

theorem gap_eq_iff (s : Finset ℕ) (r : ℕ) :
    gap s = r ↔ r ∉ s ∧ ∀ i < r, i ∈ s := by
  simp only [gap, Nat.find_eq_iff, not_not]

theorem gap_missing (s : Finset ℕ) : gap s ∉ s :=
  ((gap_eq_iff s _).mp rfl).1

theorem before_gap (s : Finset ℕ) : ∀ i < gap s, i ∈ s :=
  ((gap_eq_iff s _).mp rfl).2

private def remaining (s : Finset ℕ) (n : ℕ) := s.filter (n ≤ ·)

private theorem next_remaining (s : Finset ℕ) (n : ℕ) :
    (remaining s n).erase n = remaining s (n + 1) := by
  ext i
  simp only [remaining, Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hi, hle⟩
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hle⟩
    exact ⟨by omega, hi, by omega⟩

theorem iterate_before (s : Finset ℕ) {n : ℕ} (hn : n ≤ gap s) :
    step^[n] (start s) = ⟨n, remaining s n⟩ := by
  induction n with
  | zero =>
    simp [start, remaining]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hm : n ∈ remaining s n := Finset.mem_filter.mpr ⟨before_gap s n hn, le_rfl⟩
    simp only [step, if_pos hm, next_remaining]

theorem iterate_after (s : Finset ℕ) {n : ℕ} (hn : gap s ≤ n) :
    step^[n] (start s) = ⟨gap s, remaining s (gap s)⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_add_apply, iterate_before s le_rfl]
  apply Function.iterate_fixed
  rw [step_fixed_iff, distinct_iff]
  exact fun h => gap_missing s (Finset.mem_filter.mp h).1

/-- The first equality occurs exactly at the first missing factor. -/
theorem stable_iff (s : Finset ℕ) (n : ℕ) :
    factors (step^[n+1] (start s)) = factors (step^[n] (start s)) ↔ gap s ≤ n := by
  constructor
  · intro h
    by_contra hn
    rw [Function.iterate_succ_apply', factors_fixed_iff, distinct_iff,
      iterate_before s (by omega : n ≤ gap s)] at h
    exact h (Finset.mem_filter.mpr ⟨before_gap s n (by omega), le_rfl⟩)
  · intro hn
    rw [iterate_after s (by omega : gap s ≤ n + 1), iterate_after s hn]

/-- First stopping time, defined directly from the iterates. -/
def FirstStop (s : Finset ℕ) (r : ℕ) : Prop :=
  factors (step^[r+1] (start s)) = factors (step^[r] (start s)) ∧
  ∀ i < r, factors (step^[i+1] (start s)) ≠ factors (step^[i] (start s))

theorem firstStop_iff (s : Finset ℕ) (r : ℕ) : FirstStop s r ↔ gap s = r := by
  simp only [FirstStop, ne_eq, stable_iff]
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt (fun e => h.2 _ e le_rfl)),
    fun h => ⟨le_of_eq h, fun _ hi => not_le.mpr (h.symm ▸ hi)⟩⟩

/-- Character cost of the old factors that belong to this chain. -/
def cost (c : ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, (c + i)

theorem cost_range (c r : ℕ) :
    cost c (Finset.range r) = r * c + Nat.choose r 2 := by
  rw [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id,
    Finset.sum_range_id, Nat.choose_two_right]

theorem budget {s : Finset ℕ} {r : ℕ} (h : FirstStop s r) (c : ℕ) :
    r * c + Nat.choose r 2 ≤ cost c s := by
  rw [← cost_range, cost, cost]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  exact ((gap_eq_iff s r).mp ((firstStop_iff s r).mp h)).2 i (Finset.mem_range.mp hi)

/-- All and only the stated carry counts can occur. The slack counts
unrelated factors with one binary character each. -/
theorem sharp_budget (c d r : ℕ) :
    (∃ (s : Finset ℕ) (slack : ℕ), cost c s + slack = d ∧ FirstStop s r) ↔
      r * c + Nat.choose r 2 ≤ d := by
  constructor
  · rintro ⟨s, slack, rfl, hs⟩
    exact (budget hs c).trans (Nat.le_add_right _ _)
  · intro h
    obtain ⟨slack, he⟩ := Nat.exists_eq_add_of_le h
    refine ⟨Finset.range r, slack, ?_, ?_⟩
    · rw [cost_range, he]
    · rw [firstStop_iff, gap_eq_iff]
      exact ⟨Finset.notMem_range_self, fun _ hi => Finset.mem_range.mpr hi⟩

/-- Number of steps before the complete factor arrives, supplied by the
initial group calculation. -/
def preliminary (d : ℕ) : ℕ := if d ≤ 1 then 1 else if d = 2 then 3 else 2

/-- Character cost of the first factor in the chain. -/
def initialCost (d : ℕ) : ℕ := if d = 2 then 2 else 1

/-- A total height realized in the factor model with budget `d`. -/
def Realizes (d t : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (slack r : ℕ), cost (initialCost d) s + slack = d ∧
    FirstStop s r ∧ t = preliminary d + r

theorem realizes_iff (d t : ℕ) : Realizes d t ↔
    ∃ r, t = preliminary d + r ∧ r * initialCost d + Nat.choose r 2 ≤ d := by
  constructor
  · rintro ⟨s, slack, r, he, hs, ht⟩
    exact ⟨r, ht, (sharp_budget _ _ _).mp ⟨s, slack, he, hs⟩⟩
  · rintro ⟨r, ht, h⟩
    obtain ⟨s, slack, he, hs⟩ := (sharp_budget _ _ _).mpr h
    exact ⟨s, slack, r, he, hs, ht⟩

theorem realizes_shift (d r : ℕ) :
    Realizes d (preliminary d + r) ↔ r * initialCost d + Nat.choose r 2 ≤ d := by
  rw [realizes_iff]
  simp

/-- Largest integer whose triangular number is at most `d`. -/
def triangleBound (d : ℕ) : ℕ := (Nat.sqrt (8 * d + 1) - 1) / 2

theorem triangleBound_iff (d r : ℕ) :
    r ≤ triangleBound d ↔ Nat.choose (r + 1) 2 ≤ d := by
  have hp : 1 ≤ Nat.sqrt (8 * d + 1) := Nat.sqrt_pos.mpr (by omega)
  have hc : (r + 1) * r = Nat.choose (r + 1) 2 * 2 := by
    simpa only [Nat.choose_one_right] using Nat.succ_mul_choose_eq r 1
  have he : (r * 2 + 1) * (r * 2 + 1) = (r + 1) * r * 4 + 1 := by ring
  rw [triangleBound, Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.le_sub_iff_add_le hp,
    Nat.le_sqrt, he, hc]
  omega

theorem triangle_budget {d : ℕ} (hd : 3 ≤ d) (r : ℕ) :
    Realizes d (2 + r) ↔ Nat.choose (r + 1) 2 ≤ d := by
  have hb : preliminary d = 2 := by simp [preliminary, show ¬ d ≤ 1 by omega, show d ≠ 2 by omega]
  have hc : initialCost d = 1 := by simp [initialCost, show d ≠ 2 by omega]
  rw [← hb, realizes_shift, hc, mul_one, hb, Nat.choose_succ_succ, Nat.choose_one_right]

/-- Every height in this interval occurs in the model. -/
theorem triangle_spectrum {d : ℕ} (hd : 3 ≤ d) (t : ℕ) :
    Realizes d t ↔ 2 ≤ t ∧ t ≤ 2 + triangleBound d := by
  have hb : preliminary d = 2 := by simp [preliminary, show ¬ d ≤ 1 by omega, show d ≠ 2 by omega]
  constructor
  · intro h
    obtain ⟨r, ht, _⟩ := (realizes_iff d t).mp h
    rw [hb] at ht
    subst t
    rw [triangle_budget hd, ← triangleBound_iff] at h
    omega
  · rintro ⟨ht, ht'⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [triangle_budget hd, ← triangleBound_iff]
    omega

theorem small_spectrum (t : ℕ) :
    (Realizes 0 t ↔ t = 1) ∧ (Realizes 1 t ↔ t = 1 ∨ t = 2) ∧
      (Realizes 2 t ↔ t = 3 ∨ t = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨r, hr, hc⟩ := (realizes_iff 0 t).mp h
      change t = 1 + r at hr
      change r * 1 + Nat.choose r 2 ≤ 0 at hc
      omega
    · rintro rfl
      exact (realizes_shift 0 0).mpr (by decide)
  · constructor
    · intro h
      obtain ⟨r, hr, hc⟩ := (realizes_iff 1 t).mp h
      change t = 1 + r at hr
      change r * 1 + Nat.choose r 2 ≤ 1 at hc
      omega
    · rintro (rfl | rfl)
      · exact (realizes_shift 1 0).mpr (by decide)
      · exact (realizes_shift 1 1).mpr (by decide)
  · constructor
    · intro h
      obtain ⟨r, hr, hc⟩ := (realizes_iff 2 t).mp h
      change t = 3 + r at hr
      change r * 2 + Nat.choose r 2 ≤ 2 at hc
      omega
    · rintro (rfl | rfl)
      · exact (realizes_shift 2 0).mpr (by decide)
      · exact (realizes_shift 2 1).mpr (by decide)

end GridTower.Carries

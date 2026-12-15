import FourteenCovers.Voltage
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
## Exact branch data for the signed model

The three permutations are explicit on Flag × ZMod p. We prove that they
generate a transitive group, have the three specified orders, and satisfy
the genus-zero cycle equation. No geometric or congruence realization is
assumed in this construction.
-/

namespace FourteenCovers.Voltage

open Finset Function

variable (p : ℕ)

theorem degree [NeZero p] : Fintype.card (Sheet p) = 60 * p := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]

theorem fifth_multiple (i : Flag) (z : ZMod p) (n : ℕ) :
    (T p ^ (5*n)) (i,z) = (i, z + (n : ZMod p) * (poleStep i : ZMod p)) := by
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, fifth_power]
    simp [add_mul, add_assoc]

theorem full_power : T p ^ (5*p) = 1 := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  rw [fifth_multiple]
  simp

/-- Every path in the base lifts with a constant displacement. -/
def monodromy : Subgroup (Equiv.Perm (Sheet p)) :=
  Subgroup.closure {R p, S p, T p}

theorem lift_path (n a : ℕ) :
    ∃ g ∈ monodromy p, ∃ d : ZMod p, ∀ z, g (0,z) = (walk n a, z+d) := by
  induction n generalizing a with
  | zero => exact ⟨1, (monodromy p).one_mem, 0, fun z => by simp [walk]⟩
  | succ n ih =>
    by_cases ha : a ≤ 1
    · exact ⟨1, (monodromy p).one_mem, 0, fun z => by simp [walk, ha]⟩
    obtain ⟨g, hg, d, he⟩ := ih (a / 2)
    by_cases hb : a % 2 = 0
    · have hR : R p ∈ monodromy p := Subgroup.subset_closure (by simp)
      refine ⟨R p * g, (monodromy p).mul_mem hR hg, d + r.add (walk n (a / 2)), ?_⟩
      intro z
      rw [Equiv.Perm.mul_apply, he, R, Step.lift_apply]
      simp only [walk, if_neg ha, if_pos hb, add_assoc]
    · have hT : T p ∈ monodromy p := Subgroup.subset_closure (by simp)
      refine ⟨T p * g, (monodromy p).mul_mem hT hg, d + t.add (walk n (a / 2)), ?_⟩
      intro z
      rw [Equiv.Perm.mul_apply, he, T, Step.lift_apply]
      simp only [walk, if_neg ha, if_neg hb, add_assoc]

variable {p} [Fact p.Prime] (hp : 5 < p)
include hp

theorem five_ne_zero : (5 : ZMod p) ≠ 0 := by
  have hn : ¬ p ∣ 5 := fun h => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)
  simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp hn

theorem orbit (x : Sheet p) :
    ∃ g ∈ monodromy p, g (0,0) = x := by
  obtain ⟨i,z⟩ := x
  obtain ⟨g, hg, d, he⟩ := lift_path p 10 (path i)
  let n := ((z-d) / 5).val
  have ht : T p ∈ monodromy p := Subgroup.subset_closure (by simp)
  refine ⟨g * T p ^ (5*n), (monodromy p).mul_mem hg ((monodromy p).pow_mem ht _), ?_⟩
  rw [Equiv.Perm.mul_apply, fifth_multiple, he, spanning]
  have h₀ : poleStep 0 = 5 := by decide
  rw [h₀, Int.cast_ofNat, zero_add]
  unfold n
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (five_ne_zero hp), sub_add_cancel]

theorem transitive (x y : Sheet p) :
    ∃ g ∈ monodromy p, g x = y := by
  obtain ⟨f, hf, rfl⟩ := orbit hp x
  obtain ⟨g, hg, rfl⟩ := orbit hp y
  exact ⟨g * f⁻¹, (monodromy p).mul_mem hg ((monodromy p).inv_mem hf), by simp⟩

omit hp [Fact p.Prime] in
private theorem period_dvd {α : Type*} (f : Equiv.Perm α) (x : α) (n : ℕ) :
    minimalPeriod f x ∣ n ↔ (f ^ n) x = x := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]
  rfl

omit hp [Fact p.Prime] in
private theorem period_prime {α : Type*} (f : α → α) (x : α) {n : ℕ}
    (hn : n.Prime) (h : f^[n] x = x) (h₁ : f x ≠ x) : minimalPeriod f x = n :=
  ((Nat.dvd_prime hn).mp (isPeriodicPt_iff_minimalPeriod_dvd.mp h)).resolve_left
    (fun hh => h₁ (minimalPeriod_eq_one_iff_isFixedPt.mp hh))

omit hp [Fact p.Prime] in
theorem period_R (x : Sheet p) : minimalPeriod (R p) x = 2 := by
  obtain ⟨i,z⟩ := x
  apply period_prime _ _ (by decide)
  · rw [← Equiv.Perm.coe_pow, square]; rfl
  · intro h
    exact (returns i).2.2.2.1 (congrArg Prod.fst h)

omit hp [Fact p.Prime] in
theorem period_S (x : Sheet p) : minimalPeriod (S p) x = 3 := by
  obtain ⟨i,z⟩ := x
  apply period_prime _ _ (by decide)
  · rw [← Equiv.Perm.coe_pow, cube]; rfl
  · intro h
    exact (returns i).2.2.2.2.1 (congrArg Prod.fst h)

omit hp [Fact p.Prime] in
theorem base_period (i : Flag) : minimalPeriod t.go i = 5 := by
  apply period_prime _ _ (by decide) _ (returns i).2.2.2.2.2
  rw [← Step.trace_base, (returns i).2.2.1]

omit hp [Fact p.Prime] in
theorem period_multiple (x : Sheet p) : 5 ∣ minimalPeriod (T p) x := by
  have hs : Semiconj Prod.fst (T p) t.go := fun _ => rfl
  rw [← base_period x.1, ← isPeriodicPt_iff_minimalPeriod_dvd]
  have h := (hs.iterate_right (minimalPeriod (T p) x)) x
  rw [show (T p)^[minimalPeriod (T p) x] x = x from
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_refl _)] at h
  exact h.symm

def polar (i : Flag) : Prop := poleStep i ≠ 0

instance (i : Flag) : Decidable (polar i) := inferInstanceAs (Decidable (poleStep i ≠ 0))

theorem polar_nonzero {i : Flag} (hi : polar i) : (poleStep i : ZMod p) ≠ 0 := by
  have hsign : ∀ a : Flag, polar a → poleStep a = 5 ∨ poleStep a = -5 := by decide +kernel
  rcases hsign i hi with h | h <;> simp [h, five_ne_zero hp]

theorem period_T (x : Sheet p) :
    minimalPeriod (T p) x = if polar x.1 then 5*p else 5 := by
  obtain ⟨i,z⟩ := x
  have h5 := period_multiple (p := p) (i,z)
  have hmul := (period_dvd (T p) (i,z) (5*p)).mpr (by rw [full_power]; rfl)
  change minimalPeriod (T p) (i,z) = if polar i then 5*p else 5
  split
  next hi =>
    obtain ⟨n, hn⟩ := h5
    rw [hn] at hmul ⊢
    have hn' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hmul
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hn' with h | h
    · rw [h, mul_one] at hn
      have hh := (period_dvd (T p) (i,z) 5).mp hn.dvd
      rw [fifth_power] at hh
      exact False.elim (polar_nonzero hp hi (add_eq_left.mp (congrArg Prod.snd hh)))
    · rw [h]
  next hi =>
    have hh : poleStep i = 0 := by exact not_ne_iff.mp hi
    exact Nat.dvd_antisymm ((period_dvd _ _ _).mpr (by simp [fifth_power, hh])) h5


theorem orders : orderOf (R p) = 2 ∧ orderOf (S p) = 3 ∧ orderOf (T p) = 5*p := by
  have hd (g : Equiv.Perm (Sheet p)) : minimalPeriod g (0,0) ∣ orderOf g :=
    (period_dvd _ _ _).mpr (by rw [pow_orderOf_eq_one]; rfl)
  have hr := hd (R p)
  have hs := hd (S p)
  have ht := hd (T p)
  rw [period_R] at hr
  rw [period_S] at hs
  rw [period_T hp, if_pos (by decide : polar (0 : Flag))] at ht
  exact ⟨Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (square p)) hr,
    Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (cube p)) hs,
    Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (full_power p)) ht⟩

open Equiv.Perm

omit hp [Fact p.Prime] in
private theorem period_of_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {g c : Equiv.Perm α} (hc : c ∈ g.cycleFactorsFinset) {x : α} (hx : x ∈ c.support) :
    minimalPeriod g x = c.support.card := by
  have h (n : ℕ) : minimalPeriod g x ∣ n ↔ c.support.card ∣ n :=
    (period_dvd g x n).trans ((isCycleOn_support_of_mem_cycleFactorsFinset hc).pow_apply_eq hx)
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

omit hp [Fact p.Prime] in
/-- Count actual disjoint cycles by dividing the number of letters of a
given minimal period by that period. Here every letter moves. -/
private theorem passport {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (M : Multiset ℕ) (h₀ : 0 ∉ M)
    (hfree : ∀ x, minimalPeriod g x ≠ 1)
    (hh : ∀ n, #{x | minimalPeriod g x = n} = M.count n * n) :
    g.cycleType = M := by
  apply Multiset.ext.mpr
  intro n
  by_cases hn : n = 0
  · subst n
    have hg : 0 ∉ g.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
    simp [hg, h₀]
  let cycles := g.cycleFactorsFinset.filter fun c => n = c.support.card
  have hcard : g.cycleType.count n = cycles.card := by
    rw [cycleType_def, Multiset.count_map]
    rfl
  let letters := univ.filter fun x => minimalPeriod g x = n
  have hm : ∀ x ∈ letters, g.cycleOf x ∈ cycles := by
    intro x hx
    have hx' : g.cycleOf x ∈ g.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr
        fun he => hfree x (minimalPeriod_eq_one_iff_isFixedPt.mpr he))
    exact mem_filter.mpr ⟨hx', (mem_filter.mp hx).2.symm.trans
      (period_of_cycle hx' ((eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hx' _).mp rfl))⟩
  have hc : letters.card = cycles.card * n := by
    have hs := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hs
    rw [← hs]
    calc
      _ = ∑ _c ∈ cycles, n := by
        apply sum_congr rfl
        intro c h
        obtain ⟨hmem, hlen⟩ := mem_filter.mp h
        have hset : (letters.filter fun x => g.cycleOf x = c) = c.support := by
          ext x
          rw [mem_filter, eq_comm (a := g.cycleOf x),
            eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hmem]
          exact and_iff_right_of_imp fun hx => mem_filter.mpr
            ⟨mem_univ _, (period_of_cycle hmem hx).trans hlen.symm⟩
        rw [hset, hlen]
      _ = _ := by simp
  rw [hcard]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (hc.symm.trans (hh n))

omit hp in
theorem cycles_R : (R p).cycleType = Multiset.replicate (30*p) 2 := by
  refine passport _ _ ?_ (fun x => by simp [period_R]) ?_
  · simp [Multiset.mem_replicate]
  intro n
  rw [Multiset.count_replicate]
  by_cases h : 2 = n
  · subst n
    simp only [period_R, filter_true, card_univ, degree, if_true]
    omega
  · simp [period_R, h]

omit hp in
theorem cycles_S : (S p).cycleType = Multiset.replicate (20*p) 3 := by
  refine passport _ _ ?_ (fun x => by simp [period_S]) ?_
  · simp [Multiset.mem_replicate]
  intro n
  rw [Multiset.count_replicate]
  by_cases h : 3 = n
  · subst n
    simp only [period_S, filter_true, card_univ, degree, if_true]
    omega
  · simp [period_S, h]

omit hp [Fact p.Prime] in
private theorem pole_count : #{i : Flag | polar i} = 10 := by decide +kernel

omit hp [Fact p.Prime] in
private theorem other_count : #{i : Flag | ¬ polar i} = 50 := by decide +kernel

theorem cycles_T : (T p).cycleType = Multiset.replicate (10*p) 5 +
    Multiset.replicate 2 (5*p) := by
  have hp5 : 5*p ≠ 5 := by omega
  refine passport _ _ ?_ (fun x => by rw [period_T hp]; split <;> omega) ?_
  · simp only [Multiset.mem_add, Multiset.mem_replicate]
    omega
  intro n
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hn : 5 = n
  · subst n
    have hf : (univ.filter fun x : Sheet p => minimalPeriod (T p) x = 5) =
        univ.filter fun x : Sheet p => ¬ polar x.1 := by
      ext x
      simp only [mem_filter, period_T hp]
      split <;> simp_all
    rw [hf, ← univ_product_univ, filter_product_left (fun i => ¬ polar i), card_product,
      other_count, card_univ, ZMod.card]
    simp only [if_neg hp5, if_true]
    omega
  by_cases hl : 5*p = n
  · subst n
    have hf : (univ.filter fun x : Sheet p => minimalPeriod (T p) x = 5*p) =
        univ.filter fun x : Sheet p => polar x.1 := by
      ext x
      simp only [mem_filter, period_T hp]
      split <;> simp_all
    rw [hf, ← univ_product_univ, filter_product_left polar, card_product,
      pole_count, card_univ, ZMod.card]
    simp only [if_neg hn, if_true]
    omega
  · have hh (x : Sheet p) : minimalPeriod (T p) x ≠ n := by
      rw [period_T hp]; split <;> assumption
    simp [hh, hn, hl]


/-- For a three-point cover, this equation says the Euler characteristic
is two. The three permutations are fixed-point free by the period formulas,
so mathlib's cycleType contains every cycle. -/
theorem sphere_equation :
    (R p).cycleType.card + (S p).cycleType.card + (T p).cycleType.card =
      Fintype.card (Sheet p) + 2 := by
  rw [cycles_R, cycles_S, cycles_T hp, degree]
  simp only [Multiset.card_replicate, Multiset.card_add]
  omega

/-- The genus determined by Riemann–Hurwitz vanishes. -/
theorem genus_zero {g : ℕ} (rh : 2*g + (R p).cycleType.card + (S p).cycleType.card +
    (T p).cycleType.card = Fintype.card (Sheet p) + 2) : g = 0 := by
  have := sphere_equation hp
  omega

omit hp [Fact p.Prime] in
/-- The explicit triple distinguishes primes even if the labels of the
three branch values are forgotten. -/
theorem distinct {a b : ℕ} [NeZero a] [NeZero b] (h : a ≠ b) :
    ¬ Nonempty (Sheet a ≃ Sheet b) := by
  rintro ⟨e⟩
  have hd := Fintype.card_congr e
  rw [degree, degree] at hd
  omega

omit hp [Fact p.Prime] in
/-- Collect all the assertions about the concrete monodromy triple.
The degree and orders refer to the action on the letters themselves. -/
def Passport (a : ℕ) [NeZero a] : Prop :=
  Fintype.card (Sheet a) = 60*a ∧
  R a * S a * T a = 1 ∧
  (∀ x y : Sheet a, ∃ f ∈ monodromy a, f x = y) ∧
  (orderOf (R a) = 2 ∧ orderOf (S a) = 3 ∧ orderOf (T a) = 5*a) ∧
  (∀ x, R a x ≠ x ∧ S a x ≠ x ∧ T a x ≠ x) ∧
  (R a).cycleType = Multiset.replicate (30*a) 2 ∧
  (S a).cycleType = Multiset.replicate (20*a) 3 ∧
  (T a).cycleType = Multiset.replicate (10*a) 5 + Multiset.replicate 2 (5*a) ∧
  (R a).cycleType.card + (S a).cycleType.card + (T a).cycleType.card =
    Fintype.card (Sheet a) + 2

theorem family : Passport p := by
  refine ⟨degree _, product_one _, transitive hp, orders hp, ?_, cycles_R, cycles_S,
    cycles_T hp, sphere_equation hp⟩
  rintro ⟨i,z⟩
  exact ⟨fun h => (returns i).2.2.2.1 (congrArg Prod.fst h),
    fun h => (returns i).2.2.2.2.1 (congrArg Prod.fst h),
    fun h => (returns i).2.2.2.2.2 (congrArg Prod.fst h)⟩

omit hp [Fact p.Prime] in
/-- There are arbitrarily large degrees in this prime-indexed family. -/
theorem unbounded (N : ℕ) : ∃ a : ℕ, ∃ ha : a.Prime,
    5 < a ∧ N < 60*a ∧ @Passport a ⟨ha.ne_zero⟩ := by
  obtain ⟨a, h, ha⟩ := Nat.exists_infinite_primes (N + 6)
  letI : Fact a.Prime := ⟨ha⟩
  exact ⟨a, ha, by omega, by omega, family (by omega : 5 < a)⟩

end FourteenCovers.Voltage

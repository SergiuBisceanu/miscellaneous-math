import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# Propagation along a Frobenius orbit

After transporting the groups of principal parts to one group, pullback by
Frobenius reads the value at the next index. We solve the resulting difference
equation with zero boundary value at either end of the orbit. All sums below
are finite for the inputs to the propagation theorems.
-/

namespace FrobeniusBoundary

open Function Filter

variable {P : Type*} [AddCommGroup P] {f g h : ℤ → P}

/-- The outer solution vanishes near positive infinity. -/
noncomputable def outerPart (f : ℤ → P) (n : ℤ) : P :=
  -(∑ᶠ j, if n ≤ j then f j else 0)

/-- The inner solution vanishes near negative infinity. -/
noncomputable def innerPart (f : ℤ → P) (n : ℤ) : P :=
  ∑ᶠ j, if j < n then f j else 0

private theorem finite_cut (hf : (support f).Finite) (p : ℤ → Prop) [DecidablePred p] :
    (support fun j => if p j then f j else 0).Finite := by
  refine hf.subset ?_
  intro j hj
  contrapose! hj
  simp [notMem_support.mp hj]

/-- The order of subtraction fixes the sign of the principal part. -/
theorem outer_sub_inner (hf : (support f).Finite) (n : ℤ) :
    outerPart f n - innerPart f n = -(∑ᶠ j, f j) := by
  unfold outerPart innerPart
  rw [← neg_add', ← finsum_add_distrib (finite_cut hf (n ≤ ·)) (finite_cut hf (· < n))]
  congr 1
  apply finsum_congr
  intro j
  by_cases hj : n ≤ j
  · simp [hj, not_lt.mpr hj]
  · simp [hj, lt_of_not_ge hj]

theorem inner_step (hf : (support f).Finite) (n : ℤ) :
    innerPart f (n + 1) - innerPart f n = f n := by
  unfold innerPart
  rw [← finsum_sub_distrib (finite_cut hf (· < n + 1)) (finite_cut hf (· < n)),
    finsum_eq_single _ n]
  · simp
  · intro j hj
    have hij : j < n + 1 ↔ j < n := by omega
    simp [hij]

theorem outer_step (hf : (support f).Finite) (n : ℤ) :
    outerPart f (n + 1) - outerPart f n = f n := by
  rw [sub_eq_iff_eq_add.mp (outer_sub_inner hf (n + 1)),
    sub_eq_iff_eq_add.mp (outer_sub_inner hf n), add_sub_add_left_eq_sub]
  exact inner_step hf n

theorem outer_zero (hf : (support f).Finite) :
    ∀ᶠ n in atTop, outerPart f n = 0 := by
  obtain ⟨b, hb⟩ := hf.bddAbove
  filter_upwards [eventually_ge_atTop (b + 1)] with n hn
  unfold outerPart
  rw [neg_eq_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  split
  · exact notMem_support.mp (fun hj => by have := hb hj; omega)
  · rfl

theorem inner_zero (hf : (support f).Finite) :
    ∀ᶠ n in atBot, innerPart f n = 0 := by
  obtain ⟨b, hb⟩ := hf.bddBelow
  filter_upwards [eventually_le_atBot (b - 1)] with n hn
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  split
  · exact notMem_support.mp (fun hj => by have := hb hj; omega)
  · rfl

private theorem eq_of_step (hg : ∀ n, g (n + 1) - g n = f n)
    (hh : ∀ n, h (n + 1) - h n = f n) {i : ℤ} (hi : g i = h i) : g = h := by
  have he (j : ℤ) : g (j + 1) = h (j + 1) ↔ g j = h j := by
    rw [sub_eq_iff_eq_add.mp (hg j), sub_eq_iff_eq_add.mp (hh j), add_right_inj]
  have aux (k : ℤ) : g (i + k) = h (i + k) := by
    induction k using Int.induction_on with
    | zero => simpa
    | succ k ih => rw [← add_assoc, he]; exact ih
    | pred k ih => rw [← add_sub_assoc, ← he, sub_add_cancel]; exact ih
  funext n
  simpa using aux (n - i)

/-- Any solution regular at the outer end is the negative tail sum. -/
theorem outer_formula (hf : (support f).Finite)
    (hg : ∀ n, g (n + 1) - g n = f n) (gz : ∀ᶠ n in atTop, g n = 0) :
    g = outerPart f := by
  obtain ⟨i, hi, hi'⟩ := (gz.and (outer_zero hf)).exists
  exact eq_of_step hg (outer_step hf) (hi.trans hi'.symm)

/-- Any solution regular at the inner end is the strict initial sum. -/
theorem inner_formula (hf : (support f).Finite)
    (hh : ∀ n, h (n + 1) - h n = f n) (hz : ∀ᶠ n in atBot, h n = 0) :
    h = innerPart f := by
  obtain ⟨i, hi, hi'⟩ := (hz.and (inner_zero hf)).exists
  exact eq_of_step hh (inner_step hf) (hi.trans hi'.symm)

/-- The difference of independently given solutions equals the negative
orbit sum at every index. -/
theorem propagation (hf : (support f).Finite)
    (hg : ∀ n, g (n + 1) - g n = f n) (gz : ∀ᶠ n in atTop, g n = 0)
    (hh : ∀ n, h (n + 1) - h n = f n) (hz : ∀ᶠ n in atBot, h n = 0) (n : ℤ) :
    g n - h n = -(∑ᶠ j, f j) := by
  rw [outer_formula hf hg gz, inner_formula hf hh hz, outer_sub_inner hf]

/-- Changing the origin of the orbit preserves finite support. -/
theorem finite_shift (hf : (support f).Finite) (k : ℤ) :
    (support fun j => f (j + k)).Finite :=
  hf.preimage (Equiv.addRight k).injective.injOn

theorem outer_shift (f : ℤ → P) (k n : ℤ) :
    outerPart (fun j => f (j + k)) n = outerPart f (n + k) := by
  unfold outerPart
  rw [← finsum_comp_equiv (Equiv.addRight k) (f := fun j => if n + k ≤ j then f j else 0)]
  simp

theorem inner_shift (f : ℤ → P) (k n : ℤ) :
    innerPart (fun j => f (j + k)) n = innerPart f (n + k) := by
  unfold innerPart
  rw [← finsum_comp_equiv (Equiv.addRight k) (f := fun j => if j < n + k then f j else 0)]
  simp

theorem orbit_sum_shift (f : ℤ → P) (k : ℤ) :
    (∑ᶠ j, f (j + k)) = ∑ᶠ j, f j :=
  finsum_comp_equiv (Equiv.addRight k) (f := f)

/-- Superposition requires no disjointness of the supports. -/
theorem finite_superposition (hf : (support f).Finite) (hg : (support g).Finite) :
    (support (f + g)).Finite :=
  (hf.union hg).subset (support_add f g)

theorem outer_add (hf : (support f).Finite) (hg : (support g).Finite) (n : ℤ) :
    outerPart (f + g) n = outerPart f n + outerPart g n := by
  unfold outerPart
  rw [← neg_add, ← finsum_add_distrib (finite_cut hf (n ≤ ·)) (finite_cut hg (n ≤ ·))]
  congr 1
  apply finsum_congr
  intro j
  by_cases hj : n ≤ j <;> simp [hj]

theorem inner_add (hf : (support f).Finite) (hg : (support g).Finite) (n : ℤ) :
    innerPart (f + g) n = innerPart f n + innerPart g n := by
  unfold innerPart
  rw [← finsum_add_distrib (finite_cut hf (· < n)) (finite_cut hg (· < n))]
  apply finsum_congr
  intro j
  by_cases hj : j < n <;> simp [hj]

/-- Two translated inputs can meet at any set of orbit indices, with
cancellation allowed. Their propagated difference still adds. -/
theorem collision (hf : (support f).Finite) (hg : (support g).Finite) (a b n : ℤ) :
    let u := fun j => f (j + a) + g (j + b)
    outerPart u n - innerPart u n = -(∑ᶠ j, f j) - ∑ᶠ j, g j := by
  dsimp only
  have hu : (support fun j => f (j + a) + g (j + b)).Finite :=
    finite_superposition (finite_shift hf a) (finite_shift hg b)
  rw [outer_sub_inner hu,
    finsum_add_distrib (finite_shift hf a) (finite_shift hg b), orbit_sum_shift, orbit_sum_shift]
  abel

/-- The orbit sum is the only obstruction to a finitely supported primitive. -/
theorem compact_primitive_iff (hf : (support f).Finite) :
    (∃ u : ℤ → P, (support u).Finite ∧ ∀ n, u (n + 1) - u n = f n) ↔
      (∑ᶠ j, f j) = 0 := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨b, hb⟩ := hu.bddAbove
    obtain ⟨a, ha⟩ := hu.bddBelow
    have hz : ∀ᶠ n in atTop, u n = 0 := by
      filter_upwards [eventually_ge_atTop (b + 1)] with n hn
      exact notMem_support.mp (fun hj => by have := hb hj; omega)
    have hz' : ∀ᶠ n in atBot, u n = 0 := by
      filter_upwards [eventually_le_atBot (a - 1)] with n hn
      exact notMem_support.mp (fun hj => by have := ha hj; omega)
    simpa using (propagation hf he hz he hz' 0).symm
  · intro hs
    refine ⟨outerPart f, ?_, outer_step hf⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (outer_zero hf)
    obtain ⟨a, ha⟩ := eventually_atBot.1 (inner_zero hf)
    refine (Set.finite_Icc a b).subset ?_
    intro j hj
    have hej : outerPart f j = innerPart f j :=
      sub_eq_zero.mp (by rw [outer_sub_inner hf, hs, neg_zero])
    exact ⟨le_of_not_ge (fun h => hj (hej.trans (ha j h))),
      le_of_not_ge (fun h => hj (hb j h))⟩

/-- For a labeled finite family, the orbit sum is independent of every
choice of shift, even when several labels give the same support. -/
theorem finite_family {ι : Type*} (s : Finset ι) (F : ι → ℤ → P)
    (hF : ∀ i, (support (F i)).Finite) (k : ι → ℤ) :
    let u := fun j => ∑ i ∈ s, F i (j + k i)
    (support u).Finite ∧ (∑ᶠ j, u j) = ∑ i ∈ s, ∑ᶠ j, F i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    simp only [Finset.sum_insert hi]
    refine ⟨finite_superposition (finite_shift (hF i) (k i)) ih.1, ?_⟩
    rw [finsum_add_distrib (finite_shift (hF i) (k i)) ih.1, orbit_sum_shift, ih.2]

/-- The propagation formula for any finite number of legs, including
coincident ones, for independently given outer and inner solutions. -/
theorem family_propagation {ι : Type*} (s : Finset ι) (F : ι → ℤ → P)
    (hF : ∀ i, (support (F i)).Finite) (k : ι → ℤ)
    (hg : ∀ n, g (n + 1) - g n = ∑ i ∈ s, F i (n + k i)) (gz : ∀ᶠ n in atTop, g n = 0)
    (hh : ∀ n, h (n + 1) - h n = ∑ i ∈ s, F i (n + k i)) (hz : ∀ᶠ n in atBot, h n = 0)
    (n : ℤ) :
    g n - h n = -(∑ i ∈ s, ∑ᶠ j, F i j) := by
  obtain ⟨hu, he⟩ := finite_family s F hF k
  rw [propagation hu hg gz hh hz, he]

end FrobeniusBoundary

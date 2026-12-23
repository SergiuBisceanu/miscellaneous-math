import Mathlib

/-! A finite maximum principle for exit laws, including singular killed blocks. -/

namespace MarkovTraces.Exit

open Finset

variable {ι : Type} [Fintype ι] {A : ι → ι → ℝ} {x y z b : ι → ℝ}

/-- Once the chain is in C, its entire step remains in C. -/
def Closed (A : ι → ι → ℝ) (C : Finset ι) : Prop :=
  ∀ i ∈ C, ∑ j ∈ C, A i j = 1

/-- An exit probability is zero throughout every closed part of the killed block. -/
def TrapRule (A : ι → ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ C, Closed A C → ∀ i ∈ C, x i = 0

/-- A nonzero harmonic function would attain its maximum absolute value
on a nonempty closed set. The trap rule rules this out. -/
theorem maximum_principle (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ 1)
    (hz : ∀ i, z i = ∑ j, A i j * z j) (ht : TrapRule A z) : z = 0 := by
  classical
  funext k
  change z k = 0
  by_contra hk
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (fun i => |z i|) ⟨k, mem_univ k⟩
  have hm : 0 < |z p| := (abs_pos.mpr hk).trans_le (hp k (mem_univ k))
  let C := univ.filter (fun i => |z i| = |z p|)
  have hc : Closed A C := by
    intro i hi
    have him : |z i| = |z p| := (mem_filter.mp hi).2
    have h₁ : ∀ j ∈ univ, |A i j * z j| ≤ A i j * |z p| := by
      intro j hj
      rw [abs_mul, abs_of_nonneg (hn i j)]
      exact mul_le_mul_of_nonneg_left (hp j hj) (hn i j)
    have h₂ : |z p| ≤ ∑ j, |A i j * z j| := by
      calc
        |z p| = |∑ j, A i j * z j| := him.symm.trans (congrArg abs (hz i))
        _ ≤ _ := abs_sum_le_sum_abs _ _
    have h₃ : ∑ j, A i j * |z p| ≤ |z p| := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hm.le (hs i)
    have he := (sum_eq_sum_iff_of_le h₁).mp (le_antisymm (sum_le_sum h₁) (h₃.trans h₂))
    have hout : ∀ j ∈ univ, j ∉ C → A i j = 0 := by
      intro j hj hjc
      by_contra hne
      have h := he j hj
      rw [abs_mul, abs_of_nonneg (hn i j)] at h
      exact hjc (mem_filter.mpr ⟨hj, mul_left_cancel₀ hne h⟩)
    rw [sum_subset (subset_univ C) hout]
    apply mul_right_cancel₀ hm.ne'
    rw [sum_mul, one_mul]
    exact le_antisymm h₃ (h₂.trans (sum_le_sum h₁))
  exact hm.ne' (abs_eq_zero.mpr (ht C hc p (mem_filter.mpr ⟨mem_univ p, rfl⟩)))

/-- The first-step equations and the trap rule determine the exit law
without requiring the inverse of I − A. Apply this one exit column at a time. -/
theorem unique (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i, ∑ j, A i j ≤ 1)
    (hx : ∀ i, x i = b i + ∑ j, A i j * x j)
    (hy : ∀ i, y i = b i + ∑ j, A i j * y j)
    (tx : TrapRule A x) (ty : TrapRule A y) : x = y := by
  apply sub_eq_zero.mp
  apply maximum_principle hn hs
  · intro i
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    exact (congrArg₂ (· - ·) (hx i) (hy i)).trans (add_sub_add_left_eq_sub _ _ _)
  · intro C hc i hi
    simp only [Pi.sub_apply, tx C hc i hi, ty C hc i hi, sub_self]

open Filter Topology

/-- Probability of the specified exit after exactly n internal transitions. -/
noncomputable def term (A : ι → ι → ℝ) (b : ι → ℝ) : ℕ → ι → ℝ
  | 0 => b
  | n + 1 => fun i => ∑ j, A i j * term A b n j

private theorem finite_step (A : ι → ι → ℝ) (b : ι → ℝ) (n : ℕ) (i : ι) :
    ∑ k ∈ range (n+1), term A b k i =
      b i + ∑ j, A i j * ∑ k ∈ range n, term A b k j := by
  rw [sum_range_succ', add_comm]
  simp only [term, mul_sum]
  rw [sum_comm]

/-- Summing over the number of internal steps gives the unique exit law,
even if the chain can stay in the block forever. -/
theorem exit_series (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, b i + ∑ j, A i j ≤ 1) :
    ∃! x : ι → ℝ, (∀ i, x i = b i + ∑ j, A i j * x j) ∧ TrapRule A x ∧
      ∀ i, HasSum (fun n => term A b n i) (x i) := by
  classical
  have ha (i : ι) : ∑ j, A i j ≤ 1 := by linarith [hb i, hs i]
  have hpos (n : ℕ) (i : ι) : 0 ≤ term A b n i := by
    induction n generalizing i with
    | zero => exact hb i
    | succ n ih => exact sum_nonneg fun j _ => mul_nonneg (hn i j) (ih j)
  let p := fun n i => ∑ k ∈ range n, term A b k i
  have bound (n : ℕ) (i : ι) : p n i ≤ 1 := by
    induction n generalizing i with
    | zero => simp [p]
    | succ n ih =>
      unfold p
      rw [finite_step]
      exact le_trans (add_le_add_left (sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hn i j) (ih j)) _) (hs i)
  let u := fun i => ⨆ n, p n i
  have lim (i : ι) : Tendsto (fun n => p n i) atTop (𝓝 (u i)) := by
    apply tendsto_atTop_ciSup
    · apply monotone_nat_of_le_succ
      intro n
      simp only [p, sum_range_succ]
      exact le_add_of_nonneg_right (hpos n i)
    · refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact bound n i
  have hu (i : ι) : u i = b i + ∑ j, A i j * u j := by
    have hl := (lim i).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, p, finite_step] at hl
    exact tendsto_nhds_unique hl (tendsto_const_nhds.add
      (tendsto_finset_sum univ fun j _ => (lim j).const_mul (A i j)))
  have ht : TrapRule A u := by
    intro C hc
    have hz (n : ℕ) (i : ι) (hi : i ∈ C) : p n i = 0 := by
      induction n generalizing i with
      | zero => simp [p]
      | succ n ih =>
        have hle := sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun j _ _ => hn i j)
        have hbi : b i = 0 := by linarith [hb i, hs i, hc i hi]
        unfold p
        rw [finite_step, hbi, zero_add]
        apply sum_eq_zero
        intro j _
        by_cases hj : j ∈ C
        · exact mul_eq_zero_of_right _ (ih j hj)
        · have h' := sum_le_sum_of_subset_of_nonneg (subset_univ (insert j C))
            (fun k _ _ => hn i k)
          rw [sum_insert hj, hc i hi] at h'
          exact mul_eq_zero_of_left (by linarith [hn i j, ha i]) _
    intro i hi
    have hl := lim i
    simp only [fun n => hz n i hi] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨u, ⟨hu, ht, fun i => (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => hpos n i) _).mpr (lim i)⟩, ?_⟩
  rintro y ⟨hy, ty, _⟩
  exact unique hn ha hy hu ty ht

/-- A proposed solution passing the trap rule agrees with the path sum. -/
theorem hasSum_of_trap_rule (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, b i + ∑ j, A i j ≤ 1) (hx : ∀ i, x i = b i + ∑ j, A i j * x j)
    (tx : TrapRule A x) (i : ι) : HasSum (fun n => term A b n i) (x i) := by
  obtain ⟨u, ⟨hu, tu, h⟩, _⟩ := exit_series hn hb hs
  rw [unique hn (fun j => by linarith [hb j, hs j]) hx hu tx tu]
  exact h i

end MarkovTraces.Exit

import Pseudo.Base

/-!
The explicit coefficients in Ulgenes's equation (22).

One forward difference turns the odd basis into a Newton basis at the
nodes k(k+1). The inverse matrix is verified by a finite telescoping sum.
-/

noncomputable section
open Real
open scoped BigOperators
namespace Pseudo

/-- Ulgenes's coefficient of the basis polynomial of degree 2n−1.
Here the summation variable k is one less than the index in (22). -/
def ulgenes (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) - 1) * ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ (n - (k + 1)) * (2 * (k : ℝ) + 1) * log ((k : ℝ) + 1) /
      (((n - (k + 1)).factorial : ℝ) * ((n + k).factorial : ℝ))

namespace CoeffProof

private def D (j : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - (i : ℝ)) * (x + (i : ℝ) + 1)

private lemma D_succ (j : ℕ) (x : ℝ) :
    D (j+1) x = D j x * ((x - j) * (x + j + 1)) := by
  simp only [D, Finset.prod_range_succ]

private lemma factors (j : ℕ) (x : ℝ) :
    basis j x = (x - j) * D j x ∧ basis j (x + 1) = (x + j + 1) * D j x := by
  induction j with
  | zero => simp [basis, D]
  | succ j ih =>
    have step (y : ℝ) :
        basis (j+1) y = basis j y * (y ^ 2 - ((j : ℝ) + 1) ^ 2) := by
      simp only [basis, Finset.prod_range_succ, mul_assoc]
    rw [step, step, ih.1, ih.2, D_succ, Nat.cast_succ]
    constructor <;> ring

private lemma D_zero {k j : ℕ} (h : k < j) : D j k = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

private lemma D_diagonal (m : ℕ) : D m m = ((2*m).factorial : ℝ) := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    have e := (factors m ((m : ℝ) + 1)).1.symm.trans (factors m m).2
    rw [add_sub_cancel_left, one_mul, ih] at e
    rw [Nat.cast_succ, D_succ, e, show 2*(m+1) = 2*m+1+1 by omega,
      Nat.factorial_succ (2*m+1), Nat.factorial_succ (2*m)]
    push_cast
    ring

private def W (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m - k) / (((m-k).factorial : ℝ) * ((m+k+1).factorial : ℝ))

private lemma W_step {m k : ℕ} (hk : k < m) :
    W m (k+1) * ((m : ℝ) + (k+1) + 1) = -W m k * ((m : ℝ) - k) := by
  have he : (((m-k).factorial : ℕ) : ℝ) =
      ((m : ℝ) - k) * ((m-(k+1)).factorial : ℝ) := by
    rw [show (m-k).factorial = (m-k) * (m-(k+1)).factorial by
      simpa only [show m-(k+1)+1 = m-k by omega] using Nat.factorial_succ (m-(k+1))]
    rw [Nat.cast_mul, Nat.cast_sub hk.le]
  have hm : (m : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  have hp : (-1 : ℝ)^(m-k) = (-1 : ℝ)^(m-(k+1)) * (-1) := by
    simpa only [show m-(k+1)+1 = m-k by omega] using pow_succ (-1 : ℝ) (m-(k+1))
  unfold W
  rw [he, hp, Nat.factorial_succ (m+(k+1)), Nat.cast_mul, Nat.cast_succ,
    show m+(k+1) = m+k+1 by omega]
  push_cast
  field_simp
  ring

private def F (m j k : ℕ) : ℝ := W m k * ((m : ℝ) + k + 1) * basis j k

private lemma telescope {m k : ℕ} (hk : k < m) (j : ℕ) :
    ((m : ℝ) - j) * (W m k * (2 * (k : ℝ) + 1) * D j k) =
      F m j k - F m j (k+1) := by
  unfold F
  rw [Nat.cast_succ, W_step hk, (factors j k).1, (factors j k).2]
  ring

private lemma inverse_row (m j : ℕ) :
    (∑ k ∈ Finset.range (m+1), W m k * (2 * (k : ℝ) + 1) * D j k) =
      if j = m then 1 else 0 := by
  by_cases hj : j = m
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · rw [D_diagonal]
      unfold W
      rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        ← two_mul, Nat.factorial_succ]
      push_cast
      field_simp
    · intro k hk hkm
      have h := Finset.mem_range.mp hk
      rw [D_zero (show k < m by omega), mul_zero]
  · rw [if_neg hj]
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show (m : ℝ) ≠ j by exact_mod_cast (show m ≠ j from Ne.symm hj)))
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, mul_zero]
    have he : (∑ k ∈ Finset.range m, ((m : ℝ) - j) *
        (W m k * (2 * (k : ℝ) + 1) * D j k)) = F m j 0 - F m j m := by
      rw [← Finset.sum_range_sub' (F m j) m]
      exact Finset.sum_congr rfl fun k hk => telescope (Finset.mem_range.mp hk) j
    rw [he, show F m j 0 = 0 by simp [F, basis]]
    unfold F
    rw [(factors j m).1]
    ring

private lemma extend_sum (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (∑ j ∈ Finset.range n, c j * basis j n) = log (n.factorial : ℝ))
    {n m : ℕ} (h : n ≤ m) :
    (∑ j ∈ Finset.range m, c j * basis j n) = log (n.factorial : ℝ) := by
  rw [← hc]
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  rw [(factors j n).1]
  have hnj : n ≤ j := le_of_not_gt (fun hn => hj (Finset.mem_range.mpr hn))
  rcases hnj.eq_or_lt with he | hl
  · simp [he]
  · simp [D_zero hl]

private lemma take_difference (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (∑ j ∈ Finset.range n, c j * basis j n) = log (n.factorial : ℝ))
    {k m : ℕ} (hk : k ≤ m) :
    log ((k : ℝ) + 1) =
      ∑ j ∈ Finset.range (m+1), c j * (2 * (j : ℝ) + 1) * D j k := by
  calc
    _ = log ((k+1).factorial : ℝ) - log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity)
        (by positivity), add_sub_cancel_right]
    _ = _ := by
      rw [← extend_sum c hc (Nat.succ_le_succ hk), ← extend_sum c hc (Nat.le_succ_of_le hk),
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_succ, (factors j k).1, (factors j k).2]
      ring

private lemma inversion (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (∑ j ∈ Finset.range n, c j * basis j n) = log (n.factorial : ℝ))
    (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), W m k * (2 * (k : ℝ) + 1) * log ((k : ℝ) + 1)) =
      c m * (2 * (m : ℝ) + 1) := by
  calc
    _ = ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
        c j * (2 * (j : ℝ) + 1) * (W m k * (2 * (k : ℝ) + 1) * D j k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [take_difference c hc (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, inverse_row]
      simp

private lemma explicit_formula (m : ℕ) :
    ulgenes (m+1) = 1 / (2 * (m : ℝ) + 1) *
      ∑ k ∈ Finset.range (m+1), W m k * (2 * (k : ℝ) + 1) * log ((k : ℝ) + 1) := by
  unfold ulgenes W
  rw [Nat.cast_succ, show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_sub_add_right, show m+1+k = m+k+1 by omega]
  ring

end CoeffProof

/-- Taking a forward difference changes the Newton nodes from squares
to the numbers j(j+1). This identity holds for every real argument. -/
theorem basis_difference (m : ℕ) (x : ℝ) :
    basis m (x+1) - basis m x =
      (2*(m : ℝ)+1) * ∏ j ∈ Finset.range m, (x*(x+1) - (j : ℝ)*(j+1)) := by
  have hd : CoeffProof.D m x =
      ∏ j ∈ Finset.range m, (x*(x+1) - (j : ℝ)*(j+1)) := by
    unfold CoeffProof.D
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [(CoeffProof.factors m x).1, (CoeffProof.factors m x).2, hd]
  ring

/-- Agreement at the nonnegative integers determines every coefficient. -/
theorem coeff_eq (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (∑ j ∈ Finset.range n, c j * basis j n) = Real.log (n.factorial : ℝ))
    (m : ℕ) : c m = ulgenes (m+1) := by
  rw [CoeffProof.explicit_formula, CoeffProof.inversion c hc]
  field_simp

end Pseudo

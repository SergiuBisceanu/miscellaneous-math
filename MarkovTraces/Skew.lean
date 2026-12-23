import Mathlib

/-! A rank obstruction for observations on triples. -/

noncomputable section
namespace MarkovTraces.Skew

open Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- Row i has i entries strictly below the diagonal. -/
abbrev Slots (n : ℕ) := Σ i : Fin n, Fin i.val

theorem count (n : ℕ) : Fintype.card (Slots n) = n.choose 2 := by
  simp only [Slots, Fintype.card_sigma, Fintype.card_fin, Nat.choose_two_right]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n)

private def lower (x : Slots n → ℝ) (i j : Fin n) : ℝ :=
  if h : j.val < i.val then x ⟨i, ⟨j.val, h⟩⟩ else 0

def fill (n : ℕ) : (Slots n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun x := Matrix.of fun i j => lower x i j - lower x j i
  map_add' x y := by
    ext i j
    simp only [of_apply, add_apply, lower, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext i j
    simp only [of_apply, smul_apply, lower, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private theorem skew (x : Slots n → ℝ) : (fill n x)ᵀ = -fill n x := by
  ext i j
  exact (neg_sub (lower x i j) (lower x j i)).symm

private theorem nonzero {x : Slots n → ℝ} (h : x ≠ 0) : fill n x ≠ 0 := by
  intro he
  apply h
  funext ⟨i,j⟩
  let k : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) he
  change lower x i k - lower x k i = 0 at e
  simpa [lower, k, j.isLt, j.isLt.not_gt] using e

/-- Fewer than n choose 2 real linear measurements miss a nonzero skew matrix. -/
theorem invisible (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (ι → ℝ))
    (h : Fintype.card ι < n.choose 2) :
    ∃ Z, Z ≠ 0 ∧ Zᵀ = -Z ∧ L Z = 0 := by
  have hd : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ (Slots n → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, count]
    exact h
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.comp (fill n)) hd)
  exact ⟨fill n x, nonzero hx', skew x, hx⟩

private theorem zero_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Aᵀ = -A) (e : A 0 1 = 0) : A = 0 := by
  have f (i j) : A j i = -A i j := congrArg (fun M => M i j) h
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith [f 0 0, f 1 1, f 0 1]

/-- Each observation with two columns uses only one scalar measurement. -/
theorem invisible_triples (V : ι → Matrix (Fin n) (Fin 2) ℝ)
    (h : Fintype.card ι < n.choose 2) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, Z ≠ 0 ∧ Zᵀ = -Z ∧ ∀ i, (V i)ᵀ * Z * V i = 0 := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun Z i => ((V i)ᵀ * Z * V i) 0 1
    map_add' := by intros; funext i; simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; funext i; simp [Matrix.mul_smul, Matrix.smul_mul] }
  obtain ⟨Z, hz, hs, he⟩ := invisible L h
  refine ⟨Z, hz, hs, fun i => zero_two ?_ (congrFun he i)⟩
  rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc]

end MarkovTraces.Skew

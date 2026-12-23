import MarkovTraces.Three

/-! Algebra of a grounded inverse. The root is omitted from the index type.
No symmetry of the original transition matrix is required. -/

namespace MarkovTraces.Green

open Matrix

variable {ι κ : Type} {G H : Matrix ι ι ℝ}

/-- The diagonal records the pairs containing the root. The second clause
records pairs disjoint from the root. -/
def SamePairs (G H : Matrix ι ι ℝ) : Prop :=
  (∀ i, G i i = H i i) ∧
  ∀ i j, i ≠ j → G i i + G j j - G i j - G j i = H i i + H j j - H i j - H j i

/-- Pair data forget exactly the skew-symmetric part. -/
theorem pairs_iff_skew : SamePairs G H ↔ (H - G)ᵀ = -(H - G) := by
  constructor
  · rintro ⟨hd, hp⟩
    ext i j
    simp only [transpose_apply, sub_apply, neg_apply]
    by_cases h : i = j
    · subst j
      rw [hd]
      ring
    · linarith [hd i, hd j, hp i j h]
  · intro h
    have e (i j : ι) : H j i - G j i = -(H i j - G i j) :=
      congrArg (fun M => M i j) h
    have hd (i : ι) : G i i = H i i := by linarith [e i i]
    exact ⟨hd, fun i j _ => by linarith [hd i, hd j, e i j]⟩

/-- The nonroot part of a record containing the root and at most two other labels. -/
def SmallBlocks (G H : Matrix ι ι ℝ) : Prop :=
  ∀ s : Finset ι, s.card ≤ 2 →
    G.submatrix (fun i : s => i.val) (fun j : s => j.val) =
    H.submatrix (fun i : s => i.val) (fun j : s => j.val)

theorem eq_of_small_blocks (h : SmallBlocks G H) : G = H := by
  classical
  ext i j
  let s : Finset ι := {i, j}
  have hs : s.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  exact congrArg (fun M : Matrix s s ℝ => M ⟨i, by simp [s]⟩ ⟨j, by simp [s]⟩) (h s hs)

variable [Fintype ι] [DecidableEq ι]

theorem inverse_eq_of_small_blocks (h : SmallBlocks G H) : G⁻¹ = H⁻¹ := by
  rw [eq_of_small_blocks h]

/-- Equality of the small principal blocks of the inverses determines
the original invertible grounded matrices. -/
theorem reconstruct [Invertible G] [Invertible H] (h : SmallBlocks G⁻¹ H⁻¹) : G = H := by
  simpa only [inv_inv_of_invertible] using inverse_eq_of_small_blocks h

/-- Eliminate a block and then invert, or invert and keep the retained block. -/
theorem schur_projection [Fintype κ] [DecidableEq κ]
    (a : Matrix ι ι ℝ) (b : Matrix ι κ ℝ) (c : Matrix κ ι ℝ) (d : Matrix κ κ ℝ)
    [Invertible d] [Invertible (fromBlocks a b c d)] :
    (a - b * d⁻¹ * c)⁻¹ = (fromBlocks a b c d)⁻¹.toBlocks₁₁ := by
  letI := invertibleOfFromBlocks₂₂Invertible a b c d
  have h := congrArg Matrix.toBlocks₁₁ (invOf_fromBlocks₂₂_eq a b c d)
  simp only [invOf_eq_nonsing_inv] at h
  exact h.symm

noncomputable section

/-- Ground the weighted Laplacian at state 3, labelled 2 in Lean. -/
def grounded (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (diagonal Three.weight * (1 - Matrix.of (Three.kernel t))).submatrix
    Fin.castSucc Fin.castSucc

def two (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1+t; 1-t, 3/2]

private theorem two_product (t : ℝ) : grounded t * two t = 1 := by
  have hd : 0 < Three.scale t := by unfold Three.scale; positivity
  ext i j
  rw [mul_apply, Fin.sum_univ_two]
  simp only [grounded, submatrix_apply, diagonal_mul, Matrix.sub_apply, one_apply, of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Three.weight, Three.kernel, Three.entries, two] <;>
    field_simp <;> unfold Three.scale <;> ring

/-- The grounded inverse for the family in the example. -/
theorem grounded_inverse (t : ℝ) : (grounded t)⁻¹ = !![2, 1+t; 1-t, 3/2] :=
  Matrix.inv_eq_right_inv (two_product t)

theorem invert_two (t : ℝ) : (two t)⁻¹ = grounded t :=
  Matrix.inv_eq_left_inv (two_product t)

/-- Every 2-by-2 matrix with these three pair data is of this form. -/
theorem two_family (G : Matrix (Fin 2) (Fin 2) ℝ) :
    SamePairs (two 0) G ↔ ∃ t, G = two t := by
  constructor
  · rintro ⟨hd, hp⟩
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hp 0 1 (by decide)
    norm_num [two] at h₀ h₁ h₂
    refine ⟨G 0 1 - 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [two] <;> linarith
  · rintro ⟨t, rfl⟩
    rw [pairs_iff_skew]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [two]

theorem admissible (t : ℝ) : (∀ i j, 0 ≤ Three.kernel t i j) ↔ |t| ≤ 1/2 := by
  constructor
  · intro hn
    have hd : 0 < Three.scale t := by unfold Three.scale; positivity
    have h₁ := (le_div_iff₀ hd).mp (hn 0 2)
    have h₂ := (le_div_iff₀ hd).mp (hn 2 0)
    rw [zero_mul] at h₁ h₂
    change 0 ≤ 1 - 2*t at h₁
    change 0 ≤ 1 + 2*t at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun h => (Three.stochastic h).1

end
end MarkovTraces.Green

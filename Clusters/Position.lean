import Clusters.Count

namespace Clusters.Hull

/-- The determinant with rows (1,x,y,x²+y²), expanded after translating
the first point to the origin and subtracting the first row. -/
noncomputable def circleDet (a b c d : ℂ) : ℝ :=
  turn a b c * Complex.normSq (d-a) - turn a b d * Complex.normSq (c-a) +
    turn a c d * Complex.normSq (b-a)

/-- Ordinary general position of the seven finite marks. -/
def Plane (z : Fin 8 → ℂ) : Prop :=
  Distinct z ∧
  (∀ i j k, i ≠ 7 → j ≠ 7 → k ≠ 7 → i ≠ j → i ≠ k → j ≠ k →
    turn (z i) (z j) (z k) ≠ 0) ∧
  (∀ p i j k, p ≠ 7 → i ≠ 7 → j ≠ 7 → k ≠ 7 →
    i ≠ p → j ≠ p → k ≠ p → i ≠ j → i ≠ k → j ≠ k →
    circleDet (z p) (z i) (z j) (z k) ≠ 0)

/-- Clearing the three squared denominators converts the turn in a
finite chart to the negative of the circle determinant. -/
theorem circleDet_inv {a b c d : ℂ} (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) :
    circleDet a b c d =
      -(Complex.normSq (b-a) * Complex.normSq (c-a) * Complex.normSq (d-a)) *
        turn (b-a)⁻¹ (c-a)⁻¹ (d-a)⁻¹ := by
  have nb := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hb)).ne'
  have nc := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hc)).ne'
  have nd := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hd)).ne'
  simp only [circleDet, turn, Complex.inv_re, Complex.inv_im]
  field_simp
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private theorem turn_at_infinity {z : Fin 8 → ℂ} (h : Plane z) {p j k : Fin 8}
    (hp : p ≠ 7) (hj : j ≠ 7) (hk : k ≠ 7) (hjp : j ≠ p) (hkp : k ≠ p)
    (hjk : j ≠ k) : turn (view z p 7) (view z p j) (view z p k) ≠ 0 := by
  rw [turn_cycle_ne z h.1 p 7 j k hp hjp.symm hj.symm hkp hk]
  simpa only [view, if_true] using h.2.1 j p k hj hp hk hjp hjk hkp.symm

theorem general_of_plane {z : Fin 8 → ℂ} (h : Plane z) : General z := by
  refine ⟨h.1, ?_⟩
  intro p i j k hip hjp hkp hij hik hjk
  by_cases hp : p = 7
  · subst p
    simpa only [view, if_true] using h.2.1 i j k hip hjp hkp hij hik hjk
  have rotate : ∀ a b c : ℂ, turn a b c = turn b c a := by
    intros
    unfold turn
    ring
  by_cases hi : i = 7
  · subst i
    exact turn_at_infinity h hp hij.symm hik.symm hjp hkp hjk
  by_cases hj : j = 7
  · subst j
    rw [rotate]
    exact turn_at_infinity h hp hjk.symm hi hkp hip hik.symm
  by_cases hk : k = 7
  · subst k
    rw [rotate, rotate]
    exact turn_at_infinity h hp hi hj hip hjp hij
  have he := h.2.2 p i j k hp hi hj hk hip hjp hkp hij hik hjk
  rw [circleDet_inv (h.1 i p hi hp hip) (h.1 j p hj hp hjp) (h.1 k p hk hp hkp)] at he
  simp only [view, if_neg hp, if_neg hi, if_neg hj, if_neg hk]
  exact (mul_ne_zero_iff.mp he).2

theorem plane_of_general {z : Fin 8 → ℂ} (h : General z) : Plane z := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i j k hi hj hk hij hik hjk
    simpa only [view, if_true] using h.2 7 i j k hi hj hk hij hik hjk
  intro p i j k hp hi hj hk hip hjp hkp hij hik hjk
  have ei := h.1 i p hi hp hip
  have ej := h.1 j p hj hp hjp
  have ek := h.1 k p hk hp hkp
  rw [circleDet_inv ei ej ek]
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (Complex.normSq_pos.mpr (sub_ne_zero.mpr ei)).ne'
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr ej)).ne')
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr ek)).ne'
  · simpa only [view, if_neg hp, if_neg hi, if_neg hj, if_neg hk] using
      h.2 p i j k hip hjp hkp hij hik hjk

theorem plane_iff_general {z : Fin 8 → ℂ} : Plane z ↔ General z :=
  ⟨general_of_plane, plane_of_general⟩

end Clusters.Hull

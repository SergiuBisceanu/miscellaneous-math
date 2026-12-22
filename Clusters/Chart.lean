import Clusters.Tangent

namespace Clusters.Hull

/-- Label 7 is infinity. In the chart with pole p the value at p is unused. -/
noncomputable def view (z : Fin 8 → ℂ) (p q : Fin 8) : ℂ :=
  if p = 7 then z q else if q = 7 then 0 else (z q - z p)⁻¹

def Distinct (z : Fin 8 → ℂ) : Prop :=
  ∀ i j, i ≠ 7 → j ≠ 7 → i ≠ j → z i ≠ z j

theorem view_ne (z : Fin 8 → ℂ) (h : Distinct z) (p q r : Fin 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    view z p q ≠ view z p r := by
  by_cases hp : p = 7
  · subst p
    simpa only [view, if_true] using h q r hpq.symm hpr.symm hqr
  by_cases hq : q = 7
  · subst q
    simp only [view, if_neg hp, if_neg hqr.symm]
    exact (inv_ne_zero (sub_ne_zero.mpr (h r p hqr.symm hp hpr.symm))).symm
  by_cases hr : r = 7
  · subst r
    simp only [view, if_neg hp, if_neg hq]
    exact inv_ne_zero (sub_ne_zero.mpr (h q p hq hp hpq.symm))
  simp only [view, if_neg hp, if_neg hq, if_neg hr, ne_eq, inv_inj, sub_left_inj]
  exact h q r hq hr hqr

/-- The transition between charts is a translated, scaled reciprocal. -/
private theorem view_product (z : Fin 8 → ℂ) (h : Distinct z) (p q r : Fin 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (view z p r - view z p q) * (view z q r - view z q p) =
      if p = 7 ∨ q = 7 then 1 else ((z p - z q) * (z q - z p))⁻¹ := by
  by_cases hp : p = 7
  · subst p
    simp [view, hpq.symm, hpr.symm, sub_ne_zero.mpr (h r q hpr.symm hpq.symm hqr.symm)]
  by_cases hq : q = 7
  · subst q
    simp [view, hp, hqr.symm, sub_ne_zero.mpr (h r p hqr.symm hp hpr.symm)]
  by_cases hr : r = 7
  · subst r
    simp [view, hp, hq, mul_comm]
  have hrp' := sub_ne_zero.mpr (h r p hr hp hpr.symm)
  have hrq' := sub_ne_zero.mpr (h r q hr hq hqr.symm)
  have hpq' := sub_ne_zero.mpr (h p q hp hq hpq)
  have hqp' := sub_ne_zero.mpr (h q p hq hp hpq.symm)
  simp [view, hp, hq, hr]
  field_simp
  ring

private theorem turn_ratio (a b c : ℂ) :
    turn a b c / Complex.normSq (b-a) = ((c-a)/(b-a)).im := by
  rw [Complex.div_im, ← sub_div]
  simp only [turn, Complex.sub_re, Complex.sub_im]
  ring

/-- The oriented areas in successive charts agree after division by
positive scale factors. The identity is a cyclic cross-ratio identity. -/
theorem turn_cycle_ratio (z : Fin 8 → ℂ) (h : Distinct z) (p q r t : Fin 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (htp : t ≠ p) (htq : t ≠ q) :
    turn (view z p q) (view z p r) (view z p t) / Complex.normSq (view z p r - view z p q) =
      turn (view z q r) (view z q p) (view z q t) / Complex.normSq (view z q t - view z q p) := by
  have hc : ∀ a b c : ℂ, turn a b c = turn b c a := by
    intros
    unfold turn
    ring
  rw [hc (view z q r), turn_ratio, turn_ratio]
  congr 1
  apply (div_eq_div_iff (sub_ne_zero.mpr (view_ne z h p r q hpr hpq hqr.symm))
    (sub_ne_zero.mpr (view_ne z h q t p htq.symm hpq.symm htp))).mpr
  rw [view_product z h p q t hpq htp.symm htq.symm,
    mul_comm (view z q r - view z q p), view_product z h p q r hpq hpr hqr]

theorem turn_cycle_pos (z : Fin 8 → ℂ) (h : Distinct z) (p q r t : Fin 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (htp : t ≠ p) (htq : t ≠ q) :
    0 < turn (view z p q) (view z p r) (view z p t) ↔
      0 < turn (view z q r) (view z q p) (view z q t) := by
  have ha := Complex.normSq_pos.mpr (sub_ne_zero.mpr (view_ne z h p r q hpr hpq hqr.symm))
  have hb := Complex.normSq_pos.mpr (sub_ne_zero.mpr (view_ne z h q t p htq.symm hpq.symm htp))
  rw [← div_pos_iff_of_pos_right ha, turn_cycle_ratio z h p q r t hpq hpr hqr htp htq,
    div_pos_iff_of_pos_right hb]

theorem turn_cycle_ne (z : Fin 8 → ℂ) (h : Distinct z) (p q r t : Fin 8)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (htp : t ≠ p) (htq : t ≠ q) :
    turn (view z p q) (view z p r) (view z p t) ≠ 0 ↔
      turn (view z q r) (view z q p) (view z q t) ≠ 0 := by
  have ha := Complex.normSq_pos.mpr (sub_ne_zero.mpr (view_ne z h p r q hpr hpq hqr.symm))
  have hb := Complex.normSq_pos.mpr (sub_ne_zero.mpr (view_ne z h q t p htq.symm hpq.symm htp))
  have he := turn_cycle_ratio z h p q r t hpq hpr hqr htp htq
  have hn := iff_of_eq (congrArg (fun x : ℝ => x ≠ 0) he)
  simp only [div_ne_zero_iff] at hn
  exact ⟨fun h₁ => (hn.mp ⟨h₁, ha.ne'⟩).1, fun h₂ => (hn.mpr ⟨h₂, hb.ne'⟩).1⟩

theorem edge_cycle (z : Fin 8 → ℂ) (h : Distinct z) (p q r : Fin 8) :
    edge (view z p) p q r ↔ edge (view z q) q r p := by
  constructor
  · rintro ⟨hpq, hpr, hqr, he⟩
    refine ⟨hqr, hpq.symm, hpr.symm, ?_⟩
    intro t htq htr htp
    exact (turn_cycle_pos z h p q r t hpq hpr hqr htp htq).mp (he t htp htq htr)
  · rintro ⟨hqr, hqp, hrp, he⟩
    refine ⟨hqp.symm, hrp.symm, hqr, ?_⟩
    intro t htp htq htr
    exact (turn_cycle_pos z h p q r t hqp.symm hrp.symm hqr htp htq).mpr (he t htq htr htp)

end Clusters.Hull

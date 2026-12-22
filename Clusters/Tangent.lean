import Mathlib

namespace Clusters.Hull
open scoped Classical
open Finset

noncomputable def turn (a b c : ℂ) : ℝ :=
  (b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)

def edge (f : Fin 8 → ℂ) (p q r : Fin 8) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∀ t, t ≠ p → t ≠ q → t ≠ r → 0 < turn (f q) (f r) (f t)

/-- Height at which the segment from a to b crosses the vertical axis. -/
private noncomputable def intercept (a b : ℂ) : ℝ :=
  (b.re * a.im - a.re * b.im) / (b.re - a.re)

private theorem compare_intercepts {a b c d : ℂ} (ha : a.re < 0) (hb : 0 < b.re)
    (hc : c.re < 0) (hd : 0 < d.re) :
    intercept a b < intercept c d ↔
      0 < d.re * turn a b c - c.re * turn a b d := by
  unfold intercept turn
  rw [div_lt_div_iff₀ (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr (hc.trans hd))]
  constructor <;> intro h <;> linarith only [h]

private theorem turn_nonneg {f : Fin 8 → ℂ} {p q r : Fin 8} (h : edge f p q r)
    {t : Fin 8} (ht : t ≠ p) : 0 ≤ turn (f q) (f r) (f t) := by
  by_cases hq : t = q
  · simp [hq, turn]
  by_cases hr : t = r
  · simp [hr, turn, mul_comm]
  exact (h.2.2.2 t ht hq hr).le

/-- A supporting edge directed left to right has strictly lower intercept
than every other left-to-right segment. -/
private theorem edge_minimal {f : Fin 8 → ℂ} {p i j q r : Fin 8}
    (h : edge f p i j) (hi : (f i).re < 0) (hj : 0 < (f j).re)
    (hpq : q ≠ p) (hpr : r ≠ p) (hq : (f q).re < 0) (hr : 0 < (f r).re)
    (hne : (i,j) ≠ (q,r)) : intercept (f i) (f j) < intercept (f q) (f r) := by
  apply (compare_intercepts hi hj hq hr).mpr
  by_cases he : q = i
  · subst q
    have hri : r ≠ i := fun e => (hi.trans hr).ne (by rw [e])
    have hrj : r ≠ j := fun e => hne (by rw [e])
    have hneg := mul_neg_of_neg_of_pos hi (h.2.2.2 r hpr hri hrj)
    exact sub_pos.mpr (hneg.trans_le (mul_nonneg hr.le (turn_nonneg h hpq)))
  · have hqj : q ≠ j := fun e => (hq.trans hj).ne (by rw [e])
    have hpos := mul_pos hr (h.2.2.2 q hpq he hqj)
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hq.le (turn_nonneg h hpr)).trans_lt hpos)

/-- Minimize the intercept among crossing segments. Replacing either endpoint
by any other point on the same side cannot lower it. -/
private theorem left_to_right (f : Fin 8 → ℂ) (p : Fin 8)
    (hne : ∀ i, i ≠ p → (f i).re ≠ 0)
    (hl : ∃ i, i ≠ p ∧ (f i).re < 0) (hr : ∃ i, i ≠ p ∧ 0 < (f i).re)
    (hg : ∀ i j k, i ≠ p → j ≠ p → k ≠ p → i ≠ j → i ≠ k → j ≠ k →
      turn (f i) (f j) (f k) ≠ 0) :
    ∃! qr : Fin 8 × Fin 8, edge f p qr.1 qr.2 ∧ (f qr.1).re < 0 ∧ 0 < (f qr.2).re := by
  let s := univ.filter (fun ij : Fin 8 × Fin 8 =>
    ij.1 ≠ p ∧ ij.2 ≠ p ∧ (f ij.1).re < 0 ∧ 0 < (f ij.2).re)
  let height := fun ij : Fin 8 × Fin 8 => intercept (f ij.1) (f ij.2)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hi'⟩ := hl
    obtain ⟨j, hj, hj'⟩ := hr
    exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hi, hj, hi', hj'⟩⟩
  obtain ⟨⟨q,r⟩, hqr, hmin⟩ := exists_min_image s height hs
  obtain ⟨hpq, hpr, hq, hr'⟩ := (mem_filter.mp hqr).2
  change (f q).re < 0 at hq
  change 0 < (f r).re at hr'
  have hdiff : q ≠ r := fun e => (hq.trans hr').ne (by rw [e])
  refine ⟨(q,r), ⟨⟨hpq.symm, hpr.symm, hdiff, ?_⟩, hq, hr'⟩, ?_⟩
  · intro t htp htq htr
    have ht := hg q r t hpq hpr htp hdiff htq.symm htr.symm
    apply lt_of_le_of_ne _ ht.symm
    by_contra! hneg
    rcases lt_or_gt_of_ne (hne t htp) with ht' | ht'
    · have hle : intercept (f q) (f r) ≤ intercept (f t) (f r) :=
        hmin (t,r) (mem_filter.mpr ⟨mem_univ _, htp, hpr, ht', hr'⟩)
      unfold intercept at hle
      rw [div_le_div_iff₀ (sub_pos.mpr (hq.trans hr')) (sub_pos.mpr (ht'.trans hr'))] at hle
      have hh := mul_neg_of_pos_of_neg hr' hneg
      unfold turn at hh
      linarith only [hle, hh]
    · have hle : intercept (f q) (f r) ≤ intercept (f q) (f t) :=
        hmin (q,t) (mem_filter.mpr ⟨mem_univ _, hpq, htp, hq, ht'⟩)
      unfold intercept at hle
      rw [div_le_div_iff₀ (sub_pos.mpr (hq.trans hr')) (sub_pos.mpr (hq.trans ht'))] at hle
      have hh := mul_pos_of_neg_of_neg hq hneg
      unfold turn at hh
      linarith only [hle, hh]
  · rintro ⟨i,j⟩ ⟨he, hi, hj⟩
    by_contra hne'
    have him : (i,j) ∈ s := mem_filter.mpr ⟨mem_univ _, he.1.symm, he.2.1.symm, hi, hj⟩
    exact (hmin (i,j) him).not_gt (edge_minimal he hi hj hpq hpr hq hr' hne')

private theorem turn_neg (a b c : ℂ) : turn (-a) (-b) (-c) = turn a b c := by
  simp only [turn, Complex.neg_re, Complex.neg_im]
  ring

theorem two (f : Fin 8 → ℂ) (p : Fin 8)
    (hne : ∀ i, i ≠ p → (f i).re ≠ 0)
    (hl : ∃ i, i ≠ p ∧ (f i).re < 0) (hr : ∃ i, i ≠ p ∧ 0 < (f i).re)
    (hg : ∀ i j k, i ≠ p → j ≠ p → k ≠ p → i ≠ j → i ≠ k → j ≠ k →
      turn (f i) (f j) (f k) ≠ 0) :
    (Finset.univ.filter (fun qr : Fin 8 × Fin 8 =>
      edge f p qr.1 qr.2 ∧ (f qr.1).re * (f qr.2).re < 0)).card = 2 := by
  obtain ⟨a, ha, ua⟩ := left_to_right f p hne hl hr hg
  have right : ∃! qr : Fin 8 × Fin 8,
      edge f p qr.1 qr.2 ∧ 0 < (f qr.1).re ∧ (f qr.2).re < 0 := by
    simpa [edge, turn_neg] using
      left_to_right (fun i => -f i) p (by simpa using hne)
        (by simpa using hr) (by simpa using hl) (by simpa [turn_neg] using hg)
  obtain ⟨b, hb, ub⟩ := right
  apply Finset.card_eq_two.mpr
  refine ⟨a, b, fun e => (ha.2.1.trans hb.2.1).ne (by rw [e]), ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, hx⟩
    rcases mul_neg_iff.mp hx with h' | h'
    · exact Or.inr (ub x ⟨h, h'⟩)
    · exact Or.inl (ua x ⟨h, h'⟩)
  · rintro (rfl | rfl)
    · exact ⟨ha.1, mul_neg_of_neg_of_pos ha.2.1 ha.2.2⟩
    · exact ⟨hb.1, mul_neg_of_pos_of_neg hb.2.1 hb.2.2⟩

end Clusters.Hull

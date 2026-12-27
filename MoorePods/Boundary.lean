import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Complex

/-!
# Distinguishing the boundary intervals

Project from one tip to the real line. At a probe with coordinate `u`, the
imaginary part for a tip with coordinate `s` is `1 / (s - u)`. A probe just
below each tip and one above them all give distinct sign patterns.
-/

namespace MoorePods

noncomputable section

private def point (a z : ℂ) (u : ℝ) : ℂ :=
  z + (a - z) * ((u - I) / (u + I))

private lemma denom (u : ℝ) : (u : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private lemma on_circle (a z : ℂ) (u : ℝ) :
    dist (point a z u) z = dist a z := by
  have he : ‖(u : ℂ) - I‖ = ‖(u : ℂ) + I‖ := by
    simpa [sub_eq_add_neg] using norm_conj ((u : ℂ) + I)
  rw [dist_eq, point, add_sub_cancel_left, norm_mul, norm_div, he,
    div_self (norm_ne_zero_iff.mpr (denom u)), mul_one, dist_eq]

private lemma off_pole {a z : ℂ} (haz : a ≠ z) (u : ℝ) : point a z u ≠ a := by
  intro h
  have h₁ : ((u : ℂ) - I) / (u + I) = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr haz)
    unfold point at h
    linear_combination h
  have h₂ := (div_eq_iff (denom u)).mp h₁
  have := congrArg Complex.im h₂
  norm_num at this

private lemma coordinate {a b z : ℂ} (hab : a ≠ b) (h : dist a z = dist b z) :
    ∃ s : ℝ, b = point a z s := by
  let A := a - z
  let B := b - z
  have hn : normSq A = normSq B := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact congrArg (· ^ 2) h
  let g := I * (A + B) / (A - B)
  have hg : g.im = 0 := by
    unfold g
    rw [div_im, ← sub_div, I_mul_im, I_mul_re, add_re, add_im,
      sub_re A B, sub_im A B]
    rw [normSq_apply, normSq_apply] at hn
    rw [show (A.re + B.re) * (A.re - B.re) - (-(A.im + B.im)) * (A.im - B.im) = 0 by
      linear_combination hn, zero_div]
  refine ⟨g.re, ?_⟩
  have hsg : (g.re : ℂ) = g := Complex.ext rfl hg.symm
  have h0 : A - B ≠ 0 := sub_ne_zero.mpr (fun he => hab (sub_left_injective he))
  have he : g * (A - B) = I * (A + B) := div_mul_cancel₀ _ h0
  rw [point, ← sub_eq_iff_eq_add', ← mul_div_assoc, eq_div_iff (denom _), hsg]
  change B * (g + I) = A * (g - I)
  linear_combination -he

private lemma probe {a z : ℂ} (haz : a ≠ z) {s u : ℝ} (hus : u ≠ s) :
    point a z u ≠ point a z s ∧
    (0 < ((a - point a z u) / (point a z s - point a z u)).im ↔ u < s) := by
  have hs : ((s - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hus.symm)
  have he : (a - point a z u) * (↑(s - u : ℝ) : ℂ) =
      ((s : ℂ) + I) * (point a z s - point a z u) := by
    rw [ofReal_sub]
    unfold point
    field_simp [denom u, denom s]
    ring
  have hne : point a z u ≠ point a z s := by
    intro h
    have h₀ := mul_ne_zero (sub_ne_zero.mpr (off_pole haz u).symm) hs
    exact h₀ (by rw [he, h, sub_self, mul_zero])
  refine ⟨hne, ?_⟩
  rw [(div_eq_div_iff (sub_ne_zero.mpr hne.symm) hs).mpr he, div_ofReal_im,
    add_im, I_im, ofReal_im, zero_add, one_div_pos, sub_pos]

open Filter Topology

/-- Probe just below each real coordinate, and above all coordinates for the pole. -/
private lemma samples {m : ℕ} (o : Fin m) (s : {j : Fin m // o ≠ j} → ℝ)
    (hs : Function.Injective s) :
    ∃ u : Fin m → ℝ, (∀ i j, u i ≠ s j) ∧
      Function.Injective (fun i => fun j => u i < s j) := by
  have sample (i : Fin m) : ∃ v : ℝ, ∀ j, v ≠ s j ∧
      (v < s j ↔ if h : o ≠ i then s ⟨i, h⟩ ≤ s j else False) := by
    by_cases h : o ≠ i
    · simp only [dif_pos h]
      let k : {j : Fin m // o ≠ j} := ⟨i, h⟩
      apply Filter.Eventually.exists (f := 𝓝[<] (s k))
      refine eventually_all.mpr fun j => ?_
      rcases le_or_gt (s k) (s j) with hj | hj
      · filter_upwards [eventually_mem_nhdsWithin] with x hx
        have hlt : x < s j := lt_of_lt_of_le hx hj
        exact ⟨hlt.ne, iff_of_true hlt hj⟩
      · filter_upwards [(eventually_gt_nhds hj).filter_mono nhdsWithin_le_nhds] with x hx
        exact ⟨hx.ne', iff_of_false hx.not_gt hj.not_ge⟩
    · simp only [dif_neg h]
      apply Filter.Eventually.exists (f := atTop)
      refine eventually_all.mpr fun j => ?_
      filter_upwards [eventually_gt_atTop (s j)] with x hx
      exact ⟨hx.ne', iff_of_false hx.not_gt id⟩
  choose u hu using sample
  refine ⟨u, fun i j => (hu i j).1, ?_⟩
  intro i j hij
  have eq (k : {j : Fin m // o ≠ j}) := (hu i k).2.symm.trans
    ((Iff.of_eq (congrFun hij k)).trans (hu j k).2)
  by_cases hi : o ≠ i <;> by_cases hj : o ≠ j
  · have h₁ := eq ⟨i, hi⟩
    have h₂ := eq ⟨j, hj⟩
    simp only [dif_pos hi, dif_pos hj] at h₁ h₂
    exact congrArg Subtype.val (hs (le_antisymm (h₂.mpr le_rfl) (h₁.mp le_rfl)))
  · simpa [hi, hj] using eq ⟨i, hi⟩
  · simpa [hi, hj] using eq ⟨j, hj⟩
  · exact (not_ne_iff.mp hi).symm.trans (not_ne_iff.mp hj)

/-- The circle admits as many distinct sign patterns as there are tips. -/
theorem boundary_witnesses {m : ℕ} (a : Fin m → ℂ) {z : ℂ} {r : ℝ}
    (ha : ∀ i, dist (a i) z = r) (inj : Function.Injective a) (o : Fin m)
    (haz : a o ≠ z) :
    ∃ w : Fin m → ℂ, (∀ i, dist (w i) z = r ∧ ∀ j, w i ≠ a j) ∧
      Function.Injective (fun i => fun j : {j : Fin m // o ≠ j} =>
        0 < ((a o - w i) / (a j - w i)).im) := by
  have hc (j : {j : Fin m // o ≠ j}) :=
    coordinate (inj.ne j.property) ((ha o).trans (ha j).symm)
  choose s hs using hc
  have hinj : Function.Injective s := by
    intro i j hij
    apply Subtype.ext
    apply inj
    rw [hs i, hs j, hij]
  obtain ⟨u, hu, hd⟩ := samples o s hinj
  refine ⟨fun i => point (a o) z (u i), fun i => ⟨(on_circle _ _ _).trans (ha o), ?_⟩, ?_⟩
  · intro j
    by_cases hj : o = j
    · subst j
      exact off_pole haz _
    · rw [hs ⟨j, hj⟩]
      exact (probe haz (hu i ⟨j, hj⟩)).1
  · intro i k hik
    apply hd
    funext j
    have he := congrFun hik j
    simp only [hs j, (probe haz (hu i j)).2, (probe haz (hu k j)).2] at he
    exact he

end
end MoorePods

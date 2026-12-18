import Schedules.Space

/-!
# Dyadic intervals

A fine closed interval lies in a single coarser interval. When clipping a grid
to a nondegenerate subinterval, retain only the pieces of positive length.
Their union still contains both endpoints.
-/

noncomputable section
namespace Schedules
open Set

def left {k : ℕ} (j : Fin (2^k)) := (j.val : ℝ) / (2 : ℝ)^k

def right {k : ℕ} (j : Fin (2^k)) := ((j.val : ℝ) + 1) / (2 : ℝ)^k

theorem dyadic_separated {k : ℕ} {a b : Fin (2^k)} (h : a < b) : right a ≤ left b := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show a.val + 1 ≤ b.val from h)

theorem ancestor_exists {l k : ℕ} (h : k ≤ l) (j : Fin (2^l)) :
    ∃ i : Fin (2^k), cell l j ⊆ cell k i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : 0 < (2 : ℕ)^d := by positivity
  let i : Fin (2^k) := ⟨j.val / 2^d, (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [pow_add] using j.isLt)⟩
  have hl : i.val * 2^d ≤ j.val := Nat.div_mul_le_self _ _
  have hr : j.val + 1 ≤ (i.val + 1) * 2^d := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hd
  refine ⟨i, Icc_subset_Icc ?_ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add (2 : ℝ) k d,
      mul_comm ((2 : ℝ)^k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add (2 : ℝ) k d,
      mul_comm ((2 : ℝ)^k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

/-- The floor selects a cell extending strictly to the right for every t < r.
Closedness of the finite union then includes the endpoint r as well. -/
theorem clipped_cover {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlt : l < r)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc l r) :
    ∃ j : Fin (2^k), max l (left j) < min r (right j) ∧
      t ∈ Icc (max l (left j)) (min r (right j)) := by
  let J := {j : Fin (2^k) // max l (left j) < min r (right j)}
  let D (j : J) := Icc (max l (left j.val)) (min r (right j.val))
  have hc : IsClosed (⋃ j : J, D j) := isClosed_iUnion_of_finite fun j => isClosed_Icc
  have hsub : Ico l r ⊆ ⋃ j : J, D j := by
    intro x hx
    have hpow : 0 < (2 : ℝ)^k := by positivity
    have h0 := mul_nonneg (hl.trans hx.1) hpow.le
    have h1 := mul_lt_mul_of_pos_right (hx.2.trans_le hr) hpow
    let j : Fin (2^k) := ⟨⌊x * 2^k⌋₊, (Nat.floor_lt h0).mpr (by simpa using h1)⟩
    have hleft : max l (left j) ≤ x :=
      max_le hx.1 ((div_le_iff₀ hpow).mpr (Nat.floor_le h0))
    have hright : x < min r (right j) :=
      lt_min hx.2 ((lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one _))
    exact mem_iUnion.mpr ⟨⟨j, hleft.trans_lt hright⟩, hleft, hright.le⟩
  rw [← closure_Ico hlt.ne] at ht
  obtain ⟨j, hj⟩ := mem_iUnion.mp (closure_minimal hsub hc ht)
  exact ⟨j.val, j.property, hj⟩

end Schedules

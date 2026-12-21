import Clusters.Construction

namespace Clusters

/-- Side lengths in the order ij, ik, jk. -/
noncomputable def sides (p : Fin 7 → ℂ) (i j k : Fin 7) : ℝ × ℝ × ℝ :=
  (dist (p i) (p j), dist (p i) (p k), dist (p j) (p k))

/-- A positive common scale for all three sides. -/
def Scaled (s : ℝ) (t u : ℝ × ℝ × ℝ) : Prop := 0 < s ∧ t = s • u

private theorem construction_dist {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (i j : Fin 7) (h : i < j) :
    dist (construction a b c i) (construction a b c j) = ‖constructionFactor a b c j i‖ := by
  rw [dist_comm, dist_eq_norm, construction_sub ha hb hc h]

/-- The central triangle is 0UP. The other four attach V, W, Q, R to it,
where the indices of U, V, W, P, Q, R are 1, 2, 3, 4, 5, 6 respectively. -/
theorem star_sides {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : a + b ≠ 0) (hv : a + c ≠ 0) (hw : b + c ≠ 0) :
    let p := construction a b c
    sides p 0 1 4 = (‖a+b‖, ‖a+c‖ * ‖b+c‖ / (2 * ‖c‖), ‖a-c‖ * ‖b-c‖ / (2 * ‖c‖)) ∧
    Scaled (‖a+c‖ / (2 * ‖c‖)) (sides p 0 4 2) (‖b+c‖, 2 * ‖c‖, ‖b-c‖) ∧
    Scaled (‖b+c‖ / (2 * ‖c‖)) (sides p 0 4 3) (‖a+c‖, 2 * ‖c‖, ‖a-c‖) ∧
    Scaled (‖a+b‖ / (2 * ‖b‖)) (sides p 0 1 5) (2 * ‖b‖, ‖b+c‖, ‖b-c‖) ∧
    Scaled (‖a+b‖ / (2 * ‖a‖)) (sides p 0 1 6) (2 * ‖a‖, ‖a+c‖, ‖a-c‖) := by
  have hd := construction_dist ha hb hc
  have na := norm_pos_iff.mpr ha
  have nb := norm_pos_iff.mpr hb
  have nc := norm_pos_iff.mpr hc
  have nu := norm_pos_iff.mpr hu
  have nv := norm_pos_iff.mpr hv
  have nw := norm_pos_iff.mpr hw
  dsimp only [sides, Scaled]
  rw [dist_comm (construction a b c 4) (construction a b c 2),
    dist_comm (construction a b c 4) (construction a b c 3)]
  rw [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 0 4 (by decide),
    hd 0 5 (by decide), hd 0 6 (by decide), hd 1 4 (by decide), hd 1 5 (by decide),
    hd 1 6 (by decide), hd 2 4 (by decide), hd 3 4 (by decide)]
  simp [constructionFactor, Prod.smul_mk]
  rw [norm_sub_rev c b, norm_sub_rev c a]
  repeat' apply And.intro
  all_goals first | positivity | field_simp

/-- Swapping the two vertices after the first interchanges the first two sides. -/
def swapSides (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (t.2.1, t.1, t.2.2)

private theorem inv_add_norm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹ + b⁻¹‖ = ‖a+b‖ / (‖a‖ * ‖b‖) := by
  rw [show a⁻¹ + b⁻¹ = (a+b)/(a*b) by field_simp; ring, norm_div, norm_mul]

private theorem inv_sub_norm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹ - b⁻¹‖ = ‖a-b‖ / (‖a‖ * ‖b‖) := by
  rw [show a⁻¹ - b⁻¹ = (b-a)/(a*b) by field_simp, norm_div, norm_mul, norm_sub_rev]

/-- Reciprocation fixes the central shape and exchanges the two pairs of
outer shapes. The scales compare actual distances in the two constructions. -/
theorem star_reciprocal {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : a + b ≠ 0) (hv : a + c ≠ 0) (hw : b + c ≠ 0) :
    let p := construction a b c
    let q := construction a⁻¹ b⁻¹ c⁻¹
    Scaled (1 / (‖a‖ * ‖b‖)) (sides q 0 1 4) (sides p 0 1 4) ∧
    Scaled (‖a+c‖ / (‖a‖ * ‖c‖ * ‖a+b‖)) (sides q 0 4 2) (swapSides (sides p 0 1 5)) ∧
    Scaled (‖b+c‖ / (‖b‖ * ‖c‖ * ‖a+b‖)) (sides q 0 4 3) (swapSides (sides p 0 1 6)) ∧
    Scaled (‖a+b‖ / (‖a‖ * ‖b‖ * ‖a+c‖)) (sides q 0 1 5) (swapSides (sides p 0 4 2)) ∧
    Scaled (‖a+b‖ / (‖a‖ * ‖b‖ * ‖b+c‖)) (sides q 0 1 6) (swapSides (sides p 0 4 3)) := by
  have na := norm_pos_iff.mpr ha
  have nb := norm_pos_iff.mpr hb
  have nc := norm_pos_iff.mpr hc
  have nu := norm_pos_iff.mpr hu
  have nv := norm_pos_iff.mpr hv
  have nw := norm_pos_iff.mpr hw
  have hu' : a⁻¹ + b⁻¹ ≠ 0 := by rw [← norm_pos_iff, inv_add_norm ha hb]; positivity
  have hv' : a⁻¹ + c⁻¹ ≠ 0 := by rw [← norm_pos_iff, inv_add_norm ha hc]; positivity
  have hw' : b⁻¹ + c⁻¹ ≠ 0 := by rw [← norm_pos_iff, inv_add_norm hb hc]; positivity
  obtain ⟨p14, ⟨_, p42⟩, ⟨_, p43⟩, ⟨_, p15⟩, ⟨_, p16⟩⟩ := star_sides ha hb hc hu hv hw
  obtain ⟨q14, ⟨_, q42⟩, ⟨_, q43⟩, ⟨_, q15⟩, ⟨_, q16⟩⟩ :=
    star_sides (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc) hu' hv' hw'
  dsimp only [Scaled]
  rw [p14, p42, p43, p15, p16, q14, q42, q43, q15, q16]
  simp only [inv_add_norm ha hb, inv_add_norm ha hc, inv_add_norm hb hc, inv_sub_norm ha hc,
    inv_sub_norm hb hc, norm_inv, swapSides, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | positivity | field_simp

end Clusters

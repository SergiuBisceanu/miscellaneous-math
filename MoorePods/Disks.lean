import MoorePods.Trim

/-!
# Countably many disks suffice

Take the radius smaller than half the distance from the hub to the nearest
tip. The center can then be moved by less than the radius in any direction.
-/

namespace MoorePods

abbrev DiskCode := ℚ × ℚ × ℚ

noncomputable def DiskCode.center (c : DiskCode) : ℂ := ⟨c.1, c.2.1⟩

noncomputable def DiskCode.radius (c : DiskCode) : ℝ := c.2.2

theorem Pod.rational_disk {m : ℕ} (T : Pod m) (o : Fin m) :
    ∃ c : DiskCode, T.Straddles c.center c.radius := by
  let d (j : Fin m) := dist (T.arm j 1) T.hub
  obtain ⟨i, _, nearest⟩ := Finset.univ.exists_min_image d ⟨o, Finset.mem_univ _⟩
  have pos : 0 < d i := dist_pos.mpr (T.tip_ne_hub i)
  obtain ⟨r, hr, small⟩ := exists_rat_btwn (half_pos pos)
  obtain ⟨x, hx⟩ := exists_rat_near T.hub.re (half_pos hr)
  obtain ⟨y, hy⟩ := exists_rat_near T.hub.im (half_pos hr)
  let c : DiskCode := (x, y, r)
  have inside : dist T.hub c.center < c.radius := by
    rw [Complex.dist_eq]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
      ((add_lt_add hx hy).trans_eq (add_halves (r : ℝ)))
  refine ⟨c, inside, fun j => ?_⟩
  by_contra! h
  have short : d j < d i := calc
    d j ≤ dist (T.arm j 1) c.center + dist T.hub c.center := dist_triangle_right _ _ _
    _ < c.radius + c.radius := add_lt_add_of_le_of_lt h inside
    _ < d i := (add_lt_add small small).trans_eq (add_halves (d i))
  exact short.not_ge (nearest j (Finset.mem_univ j))

end MoorePods

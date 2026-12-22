import Clusters.Nine

namespace Clusters.Hull

private def NoLine (z : Fin 8 → ℂ) : Prop :=
  ∀ i j k, i ≠ 7 → j ≠ 7 → k ≠ 7 → i ≠ j → i ≠ k → j ≠ k →
    turn (z i) (z j) (z k) ≠ 0

private theorem viewed {z w : Fin 8 → ℂ} (hz : General z) (p : Fin 8)
    (e : Equiv.Perm (Fin 8)) (he : e p = 7) (m t : ℂ) (hm : m ≠ 0)
    (h : ∀ i, i ≠ p → w (e i) = m * view z p i + t) : Distinct w ∧ NoLine w := by
  have away (i : Fin 8) (hi : e i ≠ 7) : i ≠ p :=
    fun h => hi ((congrArg e h).trans he)
  constructor
  · intro i j hi hj hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [h i (away i hi), h j (away j hj)]
    exact fun eq => view_ne z hz.1 p i j (away i hi).symm (away j hj).symm
      (mt (congrArg e) hij) (mul_left_cancel₀ hm (add_right_cancel eq))
  · intro i j k hi hj hk hij hik hjk
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨k,rfl⟩ := e.surjective k
    rw [h i (away i hi), h j (away j hj), h k (away k hk), turn_affine]
    exact mul_ne_zero (Complex.normSq_pos.mpr hm).ne'
      (hz.2 p i j k (away i hi) (away j hj) (away k hk)
        (mt (congrArg e) hij) (mt (congrArg e) hik) (mt (congrArg e) hjk))

/-- The reciprocal triple retains all general-position conditions. -/
theorem reciprocal_plane {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Plane (marked a b c)) : Plane (marked a⁻¹ b⁻¹ c⁻¹) := by
  obtain ⟨e, m, t, he, hm, h⟩ := views ha hb hc hz.1 0
  have hw : Distinct (marked a⁻¹ b⁻¹ c⁻¹) ∧ NoLine (marked a⁻¹ b⁻¹ c⁻¹) :=
    viewed (general_of_plane hz) 0 e he m t hm h
  apply plane_of_general
  refine ⟨hw.1, ?_⟩
  intro p i j k ip jp kp ij ik jk
  obtain ⟨σ, u, v, hσ, hu, hview⟩ :=
    views (inv_ne_zero ha) (inv_ne_zero hb) (inv_ne_zero hc) hw.1 p
  let f := if p.val < 4 then marked a b c else marked a⁻¹ b⁻¹ c⁻¹
  have heq (r : Fin 8) (hr : r ≠ p) :
      f (σ r) = u * view (marked a⁻¹ b⁻¹ c⁻¹) p r + v := by
    simpa only [f, inv_inv] using hview r hr
  have hn : NoLine f := by
    unfold f
    split
    · exact hz.2.1
    · exact hw.2
  have away (r : Fin 8) (hr : r ≠ p) : σ r ≠ 7 :=
    fun h => hr (σ.injective (h.trans hσ.symm))
  have ne := hn (σ i) (σ j) (σ k) (away i ip) (away j jp) (away k kp)
    (σ.injective.ne ij) (σ.injective.ne ik) (σ.injective.ne jk)
  rw [heq i ip, heq j jp, heq k kp, turn_affine] at ne
  exact (mul_ne_zero_iff.mp ne).2

end Clusters.Hull

import GridTower.Geometry
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # The contragredient automorphism and the two families of transvections -/

namespace GridTower.Geometry
noncomputable section

variable {q : ℕ}

private def asLinear (a : G q) : V q ≃ₗ[ZMod 2] V q :=
  { a with map_smul' := ZMod.map_smul a }

/-- Identify the dual with the original vector space by the standard dot product. -/
private def dual (a : G q) : G q :=
  let d := dotProductEquiv (ZMod 2) (Fin q)
  ((d.trans (asLinear a).symm.dualMap).trans d.symm).toAddEquiv

private theorem dot_dual (a : G q) (u v : V q) :
    dual a u ⬝ᵥ v = u ⬝ᵥ a.symm v := by
  let d := dotProductEquiv (ZMod 2) (Fin q)
  change d (d.symm ((asLinear a).symm.dualMap (d u))) v = _
  rw [d.apply_symm_apply, LinearEquiv.dualMap_apply]
  rfl

private theorem dot_both (a : G q) (u v : V q) : dual a u ⬝ᵥ a v = u ⬝ᵥ v := by
  rw [dot_dual, a.symm_apply_apply]

private theorem dual_twice (a : G q) : dual (dual a) = a := by
  apply AddEquiv.ext
  intro u
  apply dotProduct_eq
  intro w
  obtain ⟨v, rfl⟩ := (dual a).surjective w
  rw [dot_both, dotProduct_comm (a u), dot_both, dotProduct_comm]

def duality (q : ℕ) : MulAut (G q) where
  toFun := dual
  invFun := dual
  left_inv := dual_twice
  right_inv := dual_twice
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    apply dotProduct_eq
    intro y
    rw [AddAut.mul_apply, dot_dual, dot_dual, dot_dual]
    rfl

theorem duality_involutive (a : G q) : duality q (duality q a) = a := dual_twice a

/-- On the complement of the fixed hyperplane, any functional vanishing
on that hyperplane is constant. -/
private theorem dot_constant {a : G q} (ha : Transvection a) {z : V q}
    (hz : ∀ v, a v = v → z ⬝ᵥ v = 0) {u v : V q} (hu : a u ≠ u) (hv : a v ≠ v) :
    z ⬝ᵥ u = z ⬝ᵥ v := by
  obtain ⟨x, _, _, h⟩ := ha
  have he := hz (u - v) (by rw [map_sub, (h u).resolve_left hu,
    (h v).resolve_left hv, add_sub_add_right_eq_sub])
  rw [dotProduct_sub] at he
  exact sub_eq_zero.mp he

private theorem dot_one {a : G q} (ha : Transvection a) {z : V q}
    (hne : z ≠ 0) (hz : ∀ v, a v = v → z ⬝ᵥ v = 0) {u : V q} (hu : a u ≠ u) :
    z ⬝ᵥ u = 1 := by
  have hd : z ⬝ᵥ u ≠ 0 := by
    intro he
    apply hne
    apply dotProduct_eq
    intro v
    rw [zero_dotProduct]
    by_cases h : a v = v
    · exact hz v h
    · exact (dot_constant ha hz h hu).trans he
  exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hd

private theorem dot_vanish (a : G q) (u v : V q) (h : a v = v) :
    (duality q a u - u) ⬝ᵥ v = 0 := by
  rw [sub_dotProduct]
  exact sub_eq_zero.mpr (by simpa only [h] using dot_both a u v)

private theorem duality_ne {a : G q} (ha : Transvection a) : duality q a ≠ 1 := by
  obtain ⟨_, _, h, _⟩ := ha
  exact fun e => h ((duality q).injective (e.trans (map_one _).symm))

theorem duality_point {a b : G q} (ha : Transvection a) (hb : Transvection b)
    (hs : SameLine a b) : ∃ x, Point x (duality q a) ∧ Point x (duality q b) := by
  obtain ⟨w, hw⟩ : ∃ w, duality q a w ≠ w := by
    by_contra! h
    exact duality_ne ha (AddEquiv.ext h)
  let x := duality q a w - w
  have hx : x ≠ 0 := sub_ne_zero.mpr hw
  have uniq (z : V q) (hz : ∀ v, a v = v → z ⬝ᵥ v = 0) : z = 0 ∨ z = x := by
    by_cases h : z = 0
    · exact .inl h
    right
    apply dotProduct_eq
    intro u
    by_cases hu : a u = u
    · exact (hz _ hu).trans (dot_vanish a w u hu).symm
    · exact (dot_one ha h hz hu).trans (dot_one ha hx (dot_vanish a w) hu).symm
  refine ⟨x, ⟨hx, duality_ne ha, fun v => ?_⟩, ⟨hx, duality_ne hb, fun v => ?_⟩⟩
  · rcases uniq _ (dot_vanish a v) with e | e
    · exact .inl (sub_eq_zero.mp e)
    · exact .inr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))
  · rcases uniq _ (fun u hu => dot_vanish b v u ((hs u).mp hu)) with e | e
    · exact .inl (sub_eq_zero.mp e)
    · exact .inr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))

private def dotShear (i j : Fin q) (h : i ≠ j) : G q where
  toFun v := v + Pi.single i (v j)
  invFun v := v - Pi.single i (v j)
  left_inv v := by simp [Pi.single_eq_of_ne h.symm]
  right_inv v := by simp [Pi.single_eq_of_ne h.symm]
  map_add' v w := by simp only [Pi.add_apply, Pi.single_add]; abel

/-- An inner realization would supply an invariant nondegenerate bilinear
form. A shear of the j-th basis vector kills every coefficient of that form. -/
theorem duality_outer (hq : 3 ≤ q) : ∀ g : G q, duality q ≠ MulAut.conj g := by
  intro g h
  have inv (a : G q) (u v : V q) : g (a u) ⬝ᵥ a v = g u ⬝ᵥ v := by
    have e : duality q a (g u) ⬝ᵥ a v = g u ⬝ᵥ v := dot_both a (g u) v
    simpa only [h, MulAut.conj_apply, AddAut.mul_apply, AddAut.inv_apply,
      AddEquiv.symm_apply_apply] using e
  let k : Fin q := ⟨0, by omega⟩
  let u : V q := Pi.single k 1
  have hu : g u = 0 := by
    funext i
    obtain ⟨j,hj,hk⟩ : ∃ j : Fin q, i ≠ j ∧ k ≠ j := by
      by_cases hi : i.val = 1
      · exact ⟨⟨2,by omega⟩, by simp [Fin.ext_iff, hi], by simp [k, Fin.ext_iff]⟩
      · exact ⟨⟨1,by omega⟩, by simp [Fin.ext_iff, hi], by simp [k, Fin.ext_iff]⟩
    have hf : dotShear i j hj u = u := by
      change u + Pi.single i (u j) = u
      simp [u, Pi.single_eq_of_ne hk.symm]
    have hv : dotShear i j hj (Pi.single j 1) = Pi.single j 1 + Pi.single i 1 := by
      simp [dotShear]
    have hm := inv (dotShear i j hj) u (Pi.single j 1)
    rw [hf, hv, dotProduct_add, dotProduct_single_one (g u) i] at hm
    exact add_left_cancel (hm.trans (add_zero _).symm)
  have he := congrFun (g.injective (hu.trans (map_zero g).symm)) k
  simp [u] at he

end
end GridTower.Geometry

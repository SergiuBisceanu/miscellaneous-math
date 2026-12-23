import GridTower.Separation
import Mathlib.GroupTheory.Sylow

/-!
# Recognizing binary transvections inside the abstract group

Any Sylow 2-subgroup fixes a nonzero vector. It contains the elementary
abelian group of all transvections with that point, together with the
identity. A central element of the Sylow subgroup therefore acts trivially
modulo the fixed point. Conversely all transvections are conjugate.
-/

namespace GridTower.Geometry

variable {q : ℕ}

private theorem add_twice (v x : V q) : v + x + x = v := by
  rw [add_assoc, twiceV, add_zero]

private def Along (x : V q) (a : G q) : Prop := ∀ v, a v = v ∨ a v = v + x

private theorem fixed_axis {x : V q} {a : G q} (ha : Along x a) : a x = x := by
  rcases ha x with h | h
  · exact h
  have he : x = 0 := a.injective (h.trans ((twiceV x).trans (map_zero a).symm))
  rw [he, map_zero]

private theorem along_square {x : V q} {a : G q} (ha : Along x a) : a * a = 1 := by
  apply AddEquiv.ext
  intro v
  rw [AddAut.mul_apply, AddAut.one_apply]
  rcases ha v with h | h
  · rw [h, h]
  · rw [h, map_add, h, fixed_axis ha, add_twice]

private theorem along_inv {x : V q} {a : G q} (ha : Along x a) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (along_square ha)

private def pencil (x : V q) : Subgroup (G q) where
  carrier := {a | Along x a}
  one_mem' := fun _ => .inl rfl
  mul_mem' := by
    intro a b ha hb v
    rw [AddAut.mul_apply]
    rcases hb v with h | h
    · rw [h]
      exact ha v
    · rw [h, map_add, fixed_axis ha]
      rcases ha v with he | he
      · exact .inr (by rw [he])
      · exact .inl (by rw [he, add_twice])
  inv_mem' := by
    intro a ha
    rw [along_inv ha]
    exact ha

private theorem pencil_two (x : V q) : IsPGroup 2 (pencil x) := by
  intro a
  refine ⟨1, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, pow_one, sq]
  exact along_square a.property

private theorem along_conj {x : V q} {a : G q} (ha : Along x a) (g : G q) :
    Along (g x) (g * a * g⁻¹) := by
  intro v
  rw [AddAut.mul_apply, AddAut.mul_apply]
  rcases ha (g⁻¹ v) with h | h
  · exact .inl (by rw [h, AddAut.inv_apply_self])
  · exact .inr (by rw [h, map_add, AddAut.inv_apply_self])

private theorem pencil_normalized {g : G q} {x : V q} (h : g x = x) :
    g ∈ (pencil x).normalizer := by
  have hi : g⁻¹ x = x := by rw [← h, AddAut.apply_inv_self, h]
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    change Along x _
    simpa only [h] using along_conj ha g
  · intro ha
    change Along x _
    simpa only [hi, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one, mul_assoc a]
      using along_conj ha g⁻¹

private theorem pencil_le_sylow (P : Sylow 2 (G q)) (x : V q)
    (hx : ∀ a ∈ P, a x = x) : pencil x ≤ P.toSubgroup := by
  have hs := P.isPGroup'.to_sup_of_normal_right' (pencil_two x)
    (fun g hg => pencil_normalized (hx g hg))
  exact le_sup_right.trans (le_of_eq (P.is_maximal' hs le_sup_left))

private theorem fixed_vector (hq : 3 ≤ q) (P : Sylow 2 (G q)) :
    ∃ x : V q, x ≠ 0 ∧ ∀ g ∈ P, g x = x := by
  have hd : 2 ∣ Nat.card (V q) := by
    rw [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    exact dvd_pow_self 2 (by omega)
  have hz : (0 : V q) ∈ MulAction.fixedPoints P.toSubgroup (V q) :=
    MulAction.mem_fixedPoints.mpr fun g => map_zero g.val
  obtain ⟨x, hx, hn⟩ := P.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (V q) hd hz
  exact ⟨x, Ne.symm hn, fun g hg => MulAction.mem_fixedPoints.mp hx ⟨g, hg⟩⟩

private theorem axis_point {x : V q} {a : G q} (ha : Point x a) : a x = x :=
  fixed_axis ha.2.2

private theorem point_conj_aux {x : V q} {a : G q} (ha : Point x a) (g : G q) :
    Point (g x) (g * a * g⁻¹) := by
  refine ⟨(map_ne_zero_iff g g.injective).mpr ha.1, ?_, along_conj ha.2.2 g⟩
  intro h
  have he := mul_inv_eq_one.mp h
  exact ha.2.1 (mul_left_cancel (he.trans (mul_one g).symm))

private theorem moved_vector {x : V q} {a : G q} (ha : Point x a) :
    ∃ v, a v = v + x := by
  by_contra h
  exact ha.2.1 (AddEquiv.ext fun v => (ha.2.2 v).resolve_right (fun hv => h ⟨v, hv⟩))

private theorem both_move {x : V q} {a b : G q} (ha : Point x a) (hb : Point x b) :
    ∃ y, a y = y + x ∧ b y = y + x := by
  obtain ⟨v, hv⟩ := moved_vector ha
  obtain ⟨w, hw⟩ := moved_vector hb
  rcases hb.2.2 v with hv' | hv'
  · rcases ha.2.2 w with hw' | hw'
    · exact ⟨v + w, by rw [map_add, hv, hw', add_right_comm],
        by rw [map_add, hv', hw, add_assoc]⟩
    · exact ⟨w, hw', hw⟩
  · exact ⟨v, hv, hv'⟩

/-- Two transvections with the same point are conjugate by a shear. Its
direction is a vector moved by both, and its linear form records where they
differ. -/
private theorem same_point_conj {x : V q} {a b : G q} (ha : Point x a) (hb : Point x b) :
    ∃ g : G q, g * a * g⁻¹ = b := by
  obtain ⟨y, hy, hy'⟩ := both_move ha hb
  have hi : ∃ i, x i ≠ 0 := by
    by_contra h
    exact ha.1 (funext fun i => not_not.mp fun he => h ⟨i, he⟩)
  obtain ⟨i, hi⟩ := hi
  have hxi : x i = 1 := (bit_cases _).resolve_left hi
  let f : Module.Dual (ZMod 2) (V q) :=
    { toFun := fun v => a v i + b v i
      map_add' := fun v w => by
        simp only [map_add, Pi.add_apply]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun c v => by
        simp only [ZMod.map_smul, Pi.smul_apply, RingHom.id_apply, smul_add] }
  have fx : f x = 0 := by
    change a x i + b x i = 0
    rw [axis_point ha, axis_point hb, CharTwo.add_self_eq_zero]
  have fy : f y = 0 := by
    change a y i + b y i = 0
    rw [hy, hy', CharTwo.add_self_eq_zero]
  have fdiff (v : V q) : a v = b v + f v • x := by
    change a v = b v + (a v i + b v i) • x
    rcases ha.2.2 v with h | h <;> rcases hb.2.2 v with k | k <;>
      simp only [h, k, Pi.add_apply, hxi, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_smul, one_smul, add_zero, zero_add, add_twice,
        (by decide : ∀ w : ZMod 2, w + 1 + w = 1)]
  let g := shearAt y f fy
  have act (v : V q) : g v = v + f v • y := rfl
  refine ⟨g, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply AddEquiv.ext
  intro v
  have fav : f (a v) = f v := by
    rcases ha.2.2 v with h | h
    · rw [h]
    · rw [h, map_add, fx, add_zero]
  rw [AddAut.mul_apply, AddAut.mul_apply, act, fav, act, map_add, ZMod.map_smul, hy',
    fdiff, smul_add, add_comm (f v • y), add_assoc]

theorem transvections_conjugate {a b : G q} (ha : Transvection a) (hb : Transvection b) :
    ∃ g : G q, g * a * g⁻¹ = b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨g, hg⟩ := point_transitive hx.1 hy.1
  have h := point_conj_aux hx g
  rw [hg] at h
  obtain ⟨f, hf⟩ := same_point_conj h hy
  exact ⟨f * g, by simpa only [mul_inv_rev, mul_assoc] using hf⟩

/-- A nonidentity central element of a Sylow 2-subgroup is a transvection. -/
theorem sylow_central_transvection (hq : 3 ≤ q) (P : Sylow 2 (G q))
    {a : G q} (ha : a ∈ P) (hne : a ≠ 1) (hcomm : ∀ g ∈ P, g * a = a * g) :
    Transvection a := by
  obtain ⟨x, hx, hfixed⟩ := fixed_vector hq P
  have hax := hfixed a ha
  refine ⟨x, hx, hne, fun v => ?_⟩
  by_cases hv : a v = v
  · exact .inl hv
  right
  by_contra hvx
  have hz : a v ≠ 0 := by
    intro he
    have h := a.injective (he.trans (map_zero a).symm)
    exact hv (he.trans h.symm)
  have hzx : a v ≠ x := by
    intro he
    have h := a.injective (he.trans hax.symm)
    exact hv (he.trans h.symm)
  obtain ⟨g, hg, hgv, he⟩ := separate hx hz hzx hv hvx
  have hgp : g ∈ P := pencil_le_sylow P x hfixed hg.2.2
  have hc := congrArg (fun t : G q => t v) (hcomm g hgp)
  simp only [AddAut.mul_apply, he, hgv] at hc
  exact hx (add_eq_left.mp hc)

private theorem image_central (hq : 3 ≤ q) (e : MulAut (G q)) (P : Sylow 2 (G q))
    {a : G q} (ha : a ∈ P) (hne : a ≠ 1) (hcomm : ∀ g ∈ P, g * a = a * g) :
    Transvection (e a) := by
  obtain ⟨Q, hQ⟩ := P.exists_comap_eq_of_injective (f := e.toMonoidHom) e.injective
  have hmem (g : G q) : e g ∈ Q ↔ g ∈ P := by
    change g ∈ Q.toSubgroup.comap e.toMonoidHom ↔ g ∈ P.toSubgroup
    rw [hQ]
  refine sylow_central_transvection hq Q ((hmem _).mpr ha)
    ((map_ne_one_iff e e.injective).mpr hne) ?_
  intro g hg
  obtain ⟨y, rfl⟩ := e.surjective g
  rw [← map_mul, ← map_mul, hcomm y ((hmem y).mp hg)]

/-- Transvections are invariant under every abstract automorphism of the
binary general linear group. -/
theorem stable (hq : 3 ≤ q) (e : MulAut (G q)) (a : G q) (ha : Transvection a) :
    Transvection (e a) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨P, hP⟩ := (pencil_two x).exists_le_sylow
  have mem : a ∈ P := hP hx.2.2
  letI : Nontrivial P.toSubgroup :=
    ⟨⟨⟨a, mem⟩, 1, fun h => hx.2.1 (congrArg Subtype.val h)⟩⟩
  letI := P.isPGroup'.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P.toSubgroup)
  let b := z.val.val
  have hb : b ∈ P := z.val.property
  have hne : b ≠ 1 := fun h => hz (Subtype.ext (Subtype.ext h))
  have hc (g : G q) (hg : g ∈ P) : g * b = b * g :=
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp z.property) ⟨g, hg⟩)
  obtain ⟨g, hg⟩ := transvections_conjugate (sylow_central_transvection hq P hb hne hc)
    (show Transvection a from ⟨x, hx⟩)
  obtain ⟨y, hy⟩ := image_central hq e P hb hne hc
  rw [← hg, map_mul, map_mul, map_inv]
  exact ⟨_, point_conj_aux hy (e g)⟩

end GridTower.Geometry

import GridTower.Separation
import GridTower.Duality

/-!
# Recovering the vector space from its transvections

The product of two distinct transvections with common point is a
transvection. Conversely, if the product is a transvection, the pair
shares a point or a fixed hyperplane. This characterizes the two kinds
of families up to duality. Once points have been recovered, a single
transvection taking y to y + x recovers addition.
-/

namespace GridTower.Geometry

variable {q : ℕ}

private theorem unique_point {a : G q} {x y : V q} (hx : Point x a) (hy : Point y a) :
    x = y := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ v := by
    by_contra! h
    exact hx.2.1 (AddEquiv.ext h)
  exact add_left_cancel (((hx.2.2 v).resolve_left hv).symm.trans ((hy.2.2 v).resolve_left hv))

private theorem carry {a : G q} {x : V q} (h : Point x a) (g : G q) :
    Point (g x) (g * a * g⁻¹) := by
  refine ⟨(map_ne_zero_iff g g.injective).mpr h.1, ?_, ?_⟩
  · intro he
    apply h.2.1
    have e := congrArg (fun y => g⁻¹ * y * g) he
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one, mul_assoc a] using e
  · intro v
    rw [AddAut.mul_apply, AddAut.mul_apply]
    rcases h.2.2 (g⁻¹ v) with e | e
    · exact .inl (by rw [e, AddAut.inv_apply_self])
    · exact .inr (by rw [e, map_add, AddAut.inv_apply_self])

private theorem invol {a : G q} {x : V q} (h : Point x a) : a * a = 1 := by
  apply AddEquiv.ext
  intro v
  rw [AddAut.mul_apply, AddAut.one_apply]
  by_cases hv : a v = v
  · rw [hv, hv]
  have e := (h.2.2 (a v)).resolve_left (fun e => hv (a.injective e))
  rw [e, (h.2.2 v).resolve_left hv, add_assoc, twiceV, add_zero]

private theorem common_product {a b : G q} {x : V q} (ha : Point x a) (hb : Point x b)
    (hne : a * b ≠ 1) : Point x (a * b) := by
  refine ⟨ha.1, hne, fun v => ?_⟩
  rw [AddAut.mul_apply]
  rcases ha.2.2 (b v) with e | e
  · rw [e]
    exact hb.2.2 v
  · rw [e]
    rcases hb.2.2 v with he | he
    · exact .inr (by rw [he])
    · exact .inl (by rw [he, add_assoc, twiceV, add_zero])

private theorem product_transvection {a b : G q} {x : V q} (ha : Point x a) (hb : Point x b)
    (hne : a ≠ b) : Transvection (a * b) :=
  ⟨x, common_product ha hb (fun e => hne (mul_right_cancel (e.trans (invol hb).symm)))⟩

/-- Distinct displacement vectors force the fixed hyperplanes to coincide. -/
theorem product_line {a b : G q} {x y : V q}
    (ha : Point x a) (hb : Point y b) (hxy : x ≠ y) (hab : Transvection (a * b)) :
    SameLine a b := by
  obtain ⟨z, hz⟩ := hab
  have hxz : x ≠ z := by
    rintro rfl
    have he : a * (a * b) = b := by rw [← mul_assoc, invol ha, one_mul]
    have h := common_product ha hz (by rw [he]; exact hb.2.1)
    rw [he] at h
    exact hxy (unique_point h hb)
  have hyz : y ≠ z := by
    rintro rfl
    have he : a * b * b = a := by rw [mul_assoc, invol hb, mul_one]
    have h := common_product hz hb (by rw [he]; exact ha.2.1)
    rw [he] at h
    exact hxy (unique_point ha h)
  have comm : a * b = b * a := by
    apply mul_right_cancel (b := a * b)
    rw [invol hz, mul_assoc b, ← mul_assoc a, invol ha, one_mul, invol hb]
  intro v
  have h := hz.2.2 v
  constructor
  · intro he
    rw [comm, AddAut.mul_apply, he] at h
    by_contra hn
    exact hyz (add_left_cancel (((hb.2.2 v).resolve_left hn).symm.trans (h.resolve_left hn)))
  · intro he
    rw [AddAut.mul_apply, he] at h
    by_contra hn
    exact hxz (add_left_cancel (((ha.2.2 v).resolve_left hn).symm.trans (h.resolve_left hn)))

private theorem unique_flag {a b : G q} {x : V q}
    (ha : Point x a) (hb : Point x b) (h : SameLine a b) : a = b := by
  apply AddEquiv.ext
  intro v
  by_cases hv : a v = v
  · exact hv.trans ((h v).mp hv).symm
  exact ((ha.2.2 v).resolve_left hv).trans ((hb.2.2 v).resolve_left (mt (h v).mpr hv)).symm

private theorem two_at_point (hq : 3 ≤ q) :
    ∃ (x : V q) (a b : G q), Point x a ∧ Point x b ∧ a ≠ b := by
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  let k : Fin q := ⟨2, by omega⟩
  let x : V q := Pi.single i 1
  let y : V q := Pi.single j 1
  let z : V q := Pi.single k 1
  have hx : x ≠ 0 := fun h => by simpa [x] using congrFun h i
  have hy : y ≠ 0 := fun h => by simpa [y] using congrFun h j
  have hz : z ≠ 0 := fun h => by simpa [z] using congrFun h k
  have hji : j ≠ i := by simp [i, j, Fin.ext_iff]
  have hki : k ≠ i := by simp [i, k, Fin.ext_iff]
  have hkj : k ≠ j := by simp [j, k, Fin.ext_iff]
  have hyx : y ≠ x := fun h => by
    simpa [x, y, Pi.single_eq_of_ne hji] using congrFun h j
  have hzx : z ≠ x := fun h => by
    simpa [z, x, Pi.single_eq_of_ne hki] using congrFun h k
  have hzy : z ≠ y := fun h => by
    simpa [z, y, Pi.single_eq_of_ne hkj] using congrFun h k
  have hzxy : z ≠ y + x := fun h => by
    simpa [z, x, y, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using congrFun h k
  obtain ⟨a, ha, he⟩ := move_at hx hy hyx
  obtain ⟨b, hb, hf, _⟩ := separate hx hz hzx hzy hzxy
  exact ⟨x, a, b, ha, hb, fun e => hx (add_eq_left.mp (he.symm.trans (by rw [e, hf])))⟩

private theorem point_exists (hq : 3 ≤ q) {x : V q} (hx : x ≠ 0) : ∃ a : G q, Point x a := by
  obtain ⟨y, a, _, ha, _, _⟩ := two_at_point hq
  obtain ⟨g, hg⟩ := point_transitive ha.1 hx
  exact ⟨_, hg ▸ carry ha g⟩

theorem innerGL_injective (hq : 3 ≤ q) :
    Function.Injective (MulAut.conj : G q → MulAut (G q)) := by
  intro f g he
  apply AddEquiv.ext
  intro x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  obtain ⟨a, ha⟩ := point_exists hq hx
  have hf : Point (f x) (MulAut.conj f a) := carry ha f
  rw [he] at hf
  exact unique_point hf (carry ha g)


/-! ## Recovering a permutation of the points -/

private def Preserves (e : MulAut (G q)) (x y : V q) : Prop :=
  ∀ a, Point x a → Point y (e a)

variable (stable : ∀ (e : MulAut (G q)) (a : G q), Transvection a → Transvection (e a))

include stable in
private theorem preserve_at (e : MulAut (G q)) {a b : G q} {x y : V q}
    (ha : Point x a) (hb : Point x b) (hne : a ≠ b)
    (ha' : Point y (e a)) (hb' : Point y (e b)) : Preserves e x y := by
  intro c hc
  obtain ⟨z, hz⟩ := stable e c ⟨x, hc⟩
  by_cases hyz : y = z
  · exact hyz.symm ▸ hz
  have common (d : G q) (hd : Point x d) (hd' : Point y (e d)) : SameLine (e d) (e c) := by
    have hne' : d ≠ c := fun h => hyz (unique_point (h ▸ hd') hz)
    have h := stable e (d * c) (product_transvection hd hc hne')
    rw [map_mul] at h
    exact product_line hd' hz hyz h
  have he : SameLine (e a) (e b) :=
    fun v => (common a ha ha' v).trans (common b hb hb' v).symm
  exact False.elim (hne (e.injective (unique_flag ha' hb' he)))

private theorem transport_point (e : MulAut (G q)) {x y : V q}
    (h : Preserves e x y) (g : G q) : Preserves e (g x) (e g y) := by
  intro a ha
  have hi := carry ha g⁻¹
  rw [AddAut.apply_inv_self] at hi
  have he := carry (h _ hi) (e g)
  rw [inv_inv, map_mul, map_mul, map_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
    one_mul, mul_assoc, mul_inv_cancel, mul_one] at he
  exact he

private theorem point_map (e : MulAut (G q)) {x y : V q} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Preserves e x y) : ∃ f : V q → V q, f 0 = 0 ∧
      (∀ v, v ≠ 0 → f v ≠ 0) ∧ ∀ v, Preserves e v (f v) := by
  have hm : ∀ v, ∃ w, (v = 0 ↔ w = 0) ∧ Preserves e v w := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, iff_of_true hv rfl, fun _ ha => (ha.1 hv).elim⟩
    obtain ⟨g, hg⟩ := point_transitive hx hv
    subst v
    refine ⟨e g y, iff_of_false hv ?_, transport_point e h g⟩
    exact (map_ne_zero_iff (e g) (e g).injective).mpr hy
  choose f hf using hm
  exact ⟨f, (hf 0).1.mp rfl, fun v => mt (hf v).1.mpr, fun v => (hf v).2⟩

private theorem recover_linear (hq : 3 ≤ q) (e : MulAut (G q))
    {x y : V q} (hx : x ≠ 0) (hy : y ≠ 0) (h : Preserves e x y) :
    ∃ g : G q, e = MulAut.conj g := by
  obtain ⟨f, hzero, hn, hf⟩ := point_map e hx hy h
  have equivariant (g : G q) (v : V q) : f (g v) = e g (f v) := by
    by_cases hv : v = 0
    · rw [hv, map_zero, hzero, map_zero]
    obtain ⟨a, ha⟩ := point_exists hq hv
    have he := hf _ _ (carry ha g)
    rw [map_mul, map_mul, map_inv] at he
    exact unique_point he (carry (hf v a ha) (e g))
  have onto : Function.Surjective f := by
    intro w
    by_cases hw : w = 0
    · exact ⟨0, hzero.trans hw.symm⟩
    obtain ⟨g, hg⟩ := point_transitive (hn x hx) hw
    obtain ⟨a, rfl⟩ := e.surjective g
    exact ⟨a x, (equivariant a x).trans hg⟩
  have bij : Function.Bijective f := Finite.surjective_iff_bijective.mp onto
  have add (v w : V q) : f (v + w) = f v + f w := by
    by_cases hv : v = 0
    · rw [hv, hzero, zero_add, zero_add]
    by_cases hw : w = 0
    · rw [hw, hzero, add_zero, add_zero]
    by_cases hvw : v = w
    · rw [hvw, twiceV, twiceV, hzero]
    obtain ⟨a, ha, he⟩ := move_at hw hv hvw
    have he' := (hf w a ha).2.2 (f v)
    rw [← equivariant, he] at he'
    exact he'.resolve_left (fun eq => hw (add_eq_left.mp (bij.injective eq)))
  let g : G q := ⟨Equiv.ofBijective f bij, add⟩
  refine ⟨g, MulEquiv.ext (fun a => AddEquiv.ext (fun v => ?_))⟩
  obtain ⟨w, rfl⟩ := g.surjective v
  rw [MulAut.conj_apply, AddAut.mul_apply, AddAut.apply_inv_self, AddAut.mul_apply]
  exact (equivariant a w).symm

/-- An automorphism preserving transvections is inner or becomes inner after
composition with the contragredient automorphism. -/
theorem outer_classification (hq : 3 ≤ q)
    (stable : ∀ (e : MulAut (G q)) (a : G q), Transvection a → Transvection (e a))
    (e : MulAut (G q)) : ∃ f : G q, e = MulAut.conj f ∨ duality q * e = MulAut.conj f := by
  obtain ⟨x, a, b, ha, hb, hne⟩ := two_at_point hq
  obtain ⟨y, ha'⟩ := stable e a ⟨x, ha⟩
  obtain ⟨z, hb'⟩ := stable e b ⟨x, hb⟩
  by_cases hyz : y = z
  · subst z
    have h := preserve_at stable e ha hb hne ha' hb'
    obtain ⟨f, hf⟩ := recover_linear hq e ha.1 ha'.1 h
    exact ⟨f, .inl hf⟩
  · have hp := stable e (a * b) (product_transvection ha hb hne)
    rw [map_mul] at hp
    have hs := product_line ha' hb' hyz hp
    obtain ⟨w, ha'', hb''⟩ := duality_point ⟨y, ha'⟩ ⟨z, hb'⟩ hs
    have h := preserve_at stable (duality q * e) ha hb hne ha'' hb''
    obtain ⟨f, hf⟩ := recover_linear hq (duality q * e) ha.1 ha''.1 h
    exact ⟨f, .inr hf⟩

end GridTower.Geometry

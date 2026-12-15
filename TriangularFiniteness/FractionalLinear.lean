import TriangularFiniteness.MatrixQuotient

/-! The projective line over a field, parametrized by the field and the
    point at infinity. Work with homogeneous coordinates until the last
    division so that the action law includes poles. -/
namespace TriangularFiniteness.ProductAction.Fractional
noncomputable section
open scoped Classical
open Local MatrixTools

variable {K : Type} [Field K]

def pt (x y : K) : Option K := if y = 0 then none else some (x/y)

def act (A : Mat K) : Option K → Option K
  | none => pt A.a A.c
  | some x => pt (A.a*x+A.b) (A.c*x+A.d)

theorem pt_scale (x y u : K) (hu : u ≠ 0) : pt (u*x) (u*y) = pt x y := by
  by_cases hy : y = 0
  · simp [pt,hy]
  simp [pt,hy,hu]
  field_simp

theorem act_pt (A : Mat K) (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    act A (pt x y) = pt (A.a*x+A.b*y) (A.c*x+A.d*y) := by
  by_cases hy : y = 0
  · subst y
    simpa [pt,act,mul_comm] using (pt_scale A.a A.c x (h.resolve_right (by simp))).symm
  have hp : pt x y = some (x/y) := if_neg hy
  rw [hp,act,← pt_scale _ _ y hy]
  congr 1 <;> field_simp

theorem col₁ (g : Linear K) : g.val.a ≠ 0 ∨ g.val.c ≠ 0 := by
  by_contra! h
  have hd := g.det
  simp [Mat.det,h.1,h.2] at hd

theorem col₂ (g : Linear K) (x : K) :
    g.val.a*x + g.val.b ≠ 0 ∨ g.val.c*x + g.val.d ≠ 0 := by
  by_contra! h
  apply g.det.ne_zero
  unfold Mat.det
  linear_combination g.val.a * h.2 - g.val.c * h.1

theorem mul_act (g h : Linear K) (x : Option K) :
    act (g*h).val x = act g.val (act h.val x) := by
  change act (g.val.mul h.val) x = _
  cases x with
  | none => rw [act,act,act_pt _ _ _ (col₁ h)]; rfl
  | some x =>
    rw [act,act,act_pt _ _ _ (col₂ h x)]
    simp only [Mat.mul]
    congr 1 <;> ring

theorem id_act (x : Option K) : act (1 : Linear K).val x = x := by
  change act idm x = x
  cases x <;> simp [act,idm,pt]

def linear (K : Type) [Field K] : Linear K →* Equiv.Perm (Option K) where
  toFun g := {
    toFun := act g.val
    invFun := act (g⁻¹).val
    left_inv x := by rw [← mul_act,inv_mul_cancel,id_act]
    right_inv x := by rw [← mul_act,mul_inv_cancel,id_act] }
  map_one' := Equiv.ext id_act
  map_mul' g h := Equiv.ext (mul_act g h)

theorem scalars : (Linear.scalar K).range ≤ (linear K).ker := by
  rintro _ ⟨u,rfl⟩
  apply Equiv.ext
  intro x
  change act (scale (u : K) idm) x = x
  cases x with
  | none => simp [act,scale,idm,pt]
  | some x => simp [act,scale,idm,pt,u.ne_zero]

def action (K : Type) [Field K] : Projective K →* Equiv.Perm (Option K) :=
  QuotientGroup.lift _ _ scalars

theorem action_mk (g : Linear K) (x : Option K) :
    action K (Projective.mk K g) x = act g.val x := rfl
private theorem fixed_infty (A : Mat K) (h : act A none = none) : A.c = 0 := by
  by_contra hn
  simp [act,pt,hn] at h

private theorem fixed_eq (A : Mat K) (x : K) (h : act A (some x) = some x) :
    A.a*x + A.b = x*(A.c*x + A.d) := by
  by_cases hn : A.c*x + A.d = 0
  · simp [act,pt,hn] at h
  simp [act,pt,hn] at h
  exact (div_eq_iff hn).mp h

private theorem two_fixed (A : Mat K) (x y : K) (h : some x ≠ some y)
    (hx : act A (some x) = some x) (hy : act A (some y) = some y) :
    A.a - A.d = A.c*(x+y) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (fun e => h (congrArg some e)))
  linear_combination fixed_eq A x hx - fixed_eq A y hy

private theorem three_fixed (g : Linear K) (x y : K) (h : some x ≠ some y)
    (hx : act g.val (some x) = some x) (hy : act g.val (some y) = some y)
    (hc : g.val.c = 0) : Projective.mk K g = 1 := by
  have ha := two_fixed g.val x y h hx hy
  rw [hc,zero_mul,sub_eq_zero] at ha
  have hb : g.val.b = 0 := by
    have H := fixed_eq g.val x hx
    rw [hc,ha] at H
    linear_combination H
  have hd : IsUnit g.val.d := by
    have H := g.det
    rw [Mat.det,ha,hc,mul_zero,sub_zero] at H
    exact (IsUnit.mul_iff.mp H).1
  have he : g = Linear.scalar K hd.unit := by
    apply Linear.inj
    change g.val = scale (hd.unit : K) idm
    rw [IsUnit.unit_spec]
    generalize g.val = A at *
    cases A
    simp_all only [scale,idm,mul_one,mul_zero]
  rw [he,Projective.scalar_trivial]

/-- A projectivity fixing three distinct points is scalar. -/
theorem sharp (g : Projective K) (x y z : Option K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : action K g x = x) (hy : action K g y = y) (hz : action K g z = z) : g = 1 := by
  obtain ⟨A,rfl⟩ := Projective.onto g
  rw [action_mk] at hx hy hz
  cases x <;> cases y <;> cases z <;> try contradiction
  · exact three_fixed A _ _ hyz hy hz (fixed_infty _ hx)
  · exact three_fixed A _ _ hxz hx hz (fixed_infty _ hy)
  · exact three_fixed A _ _ hxy hx hy (fixed_infty _ hz)
  · rename_i x y z
    apply three_fixed A x y hxy hx hy
    have hm := (two_fixed _ _ _ hxy hx hy).symm.trans (two_fixed _ _ _ hxz hx hz)
    by_contra hn
    exact hyz (congrArg some (add_left_cancel (mul_left_cancel₀ hn hm)))

variable {R : Type} [CommRing R] (f : R →+* K)

def specialAction : SL R →* Equiv.Perm (Option K) where
  toFun s := action K (Projective.reduce f (Projective.mk R (Linear.special s)))
  map_one' := by
    rw [show Linear.special (1 : SL R) = 1 from Linear.inj rfl,map_one,map_one,map_one]
  map_mul' s t := by
    rw [show Linear.special (s*t) = Linear.special s * Linear.special t from Linear.inj rfl,
      map_mul,map_mul,map_mul]

theorem translation (a : R) (x : K) :
    specialAction f (SL.U a) (some x) = some (x + f a) := by
  change act (Linear.mapMat f (Mat.u a)) (some x) = _
  simp [act,pt,Linear.mapMat,Mat.u]

theorem unique_fixed (x : Option K) :
    specialAction f (SL.U 1) x = x ↔ x = none := by
  cases x with
  | none =>
    change act (Linear.mapMat f (Mat.u 1)) none = _ ↔ _
    simp [act,pt,Linear.mapMat,Mat.u]
  | some x => simp [translation]

theorem trans (hf : Function.Surjective f) (x y : Option K) :
    ∃ s, specialAction f s x = y := by
  have h (z : Option K) : ∃ s, specialAction f s none = z := by
    cases z with
    | none => exact ⟨1,by rw [map_one]; rfl⟩
    | some z =>
      obtain ⟨a,rfl⟩ := hf z
      have hw : specialAction f SL.W none = some 0 := by
        change act (Linear.mapMat f ⟨0,-1,1,0⟩) none = _
        simp [act,pt,Linear.mapMat]
      exact ⟨SL.U a * SL.W,by rw [map_mul,Equiv.Perm.mul_apply,hw,translation,zero_add]⟩
  obtain ⟨s,rfl⟩ := h x
  obtain ⟨t,rfl⟩ := h y
  exact ⟨t*s⁻¹,by rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self]⟩

end
end TriangularFiniteness.ProductAction.Fractional

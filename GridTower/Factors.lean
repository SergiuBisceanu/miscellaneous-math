import GridTower.Affine
import GridTower.Shears
import Mathlib.Data.Finite.Card

/-!
# Separating the constant and affine factors

An automorphism of K × (V ⋊ H) cannot project the translations nontrivially
onto K when K has no nontrivial normal subgroup of exponent two. Applying
this to the inverse forces the K factor to centralize V. Its projection to
the affine group is consequently abelian, and hence central.
-/

namespace GridTower.Factors
open GridTower.Shears GridTower.Affine SemidirectProduct

variable {K F : Type*} [Group K] [Group F]

def NoTwo (K : Type*) [Group K] : Prop :=
  ∀ P : Subgroup K, P.Normal → (∀ p ∈ P, p ^ 2 = 1) → ∀ p ∈ P, p = 1

theorem centerless_of_complete (hb : Function.Bijective (MulAut.conj : K → MulAut K)) :
    Centerless K := by
  intro x hx
  apply hb.injective
  apply MulEquiv.ext
  intro y
  simp [MulAut.conj_apply, hx y]

/-- A direct product with two characteristic factors. -/
noncomputable def separate [Finite K] [Finite F]
    (hl : ∀ (e : MulAut (K × F)) (k : K), (e (k,1)).2 = 1)
    (hr : ∀ (e : MulAut (K × F)) (f : F), (e (1,f)).1 = 1) :
    MulAut (K × F) ≃* MulAut K × MulAut F := by
  let combine : MulAut K × MulAut F →* MulAut (K × F) :=
    { toFun := fun p => p.1.prodCongr p.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine (MulEquiv.ofBijective combine ⟨?_, ?_⟩).symm
  · intro f g h
    exact Prod.ext (MulEquiv.ext fun k => congrArg (fun e : MulAut (K × F) => (e (k,1)).1) h)
      (MulEquiv.ext fun t => congrArg (fun e : MulAut (K × F) => (e (1,t)).2) h)
  · intro e
    let a := (MonoidHom.fst K F).comp (e.toMonoidHom.comp (MonoidHom.inl K F))
    let b := (MonoidHom.snd K F).comp (e.toMonoidHom.comp (MonoidHom.inr K F))
    have ha (k : K) : e (k,1) = (a k, 1) := Prod.ext rfl (hl e k)
    have hb (t : F) : e (1,t) = (1, b t) := Prod.ext (hr e t) rfl
    have h₁ : Function.Injective a := fun x y h =>
      congrArg Prod.fst (e.injective ((ha x).trans (by rw [h, ← ha])))
    have h₂ : Function.Injective b := fun x y h =>
      congrArg Prod.snd (e.injective ((hb x).trans (by rw [h, ← hb])))
    refine ⟨(MulEquiv.ofBijective a (Finite.injective_iff_bijective.mp h₁),
      MulEquiv.ofBijective b (Finite.injective_iff_bijective.mp h₂)), ?_⟩
    apply MulEquiv.ext
    rintro ⟨x, y⟩
    change (a x, b y) = e (x, y)
    simpa [ha, hb] using (map_mul e (x,1) (1,y)).symm

/-- The case of a centerless group with no nontrivial maps into the other factor. -/
noncomputable def perfectSplit [Finite K] [Finite F] (hc : Centerless K)
    (h : ∀ χ : K →* F, ∀ k, χ k = 1) : MulAut (K × F) ≃* MulAut K × MulAut F := by
  have hl (e : MulAut (K × F)) (k : K) : (e (k,1)).2 = 1 :=
    h ((MonoidHom.snd K F).comp (e.toMonoidHom.comp (MonoidHom.inl K F))) k
  refine separate hl ?_
  intro e f
  apply hc
  intro k
  have he : (1,f) * e.symm (k,1) = e.symm (k,1) * (1,f) := by
    simp [Prod.ext_iff, hl e.symm k]
  have hm := congrArg e he
  rw [map_mul, map_mul, e.apply_symm_apply] at hm
  exact congrArg Prod.fst hm

variable {V : Type*} [CommGroup V] {H : Subgroup (MulAut V)}

private theorem centralizes (t : GroupOf H)
    (he : ∀ v : V, t * inl v = inl v * t) : t.right = 1 := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro v
  have h := congrArg SemidirectProduct.left (he v)
  simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] at h
  rw [mul_comm v] at h
  exact mul_left_cancel h

theorem affine_centerless (hf : TrivialFixed H) : Centerless (GroupOf H) := by
  intro t ht
  apply SemidirectProduct.ext
  · apply hf
    intro h
    have he := congrArg SemidirectProduct.left (ht (inr h))
    simp only [mul_left, left_inr, right_inr, map_one, mul_one, one_mul] at he
    exact he.symm
  · exact centralizes t (fun v => ht _)

private theorem translation (hn : NoTwo K) (hp : ∀ v : V, v ^ 2 = 1)
    (e : MulAut (K × GroupOf H)) (v : V) : (e (1,inl v)).1 = 1 := by
  let φ : K × GroupOf H →* K × H :=
    (MonoidHom.fst K _).prod (rightHom.comp (MonoidHom.snd K _))
  let p := (MonoidHom.fst K (GroupOf H)).comp e.toMonoidHom
  have ps : Function.Surjective p := fun k =>
    ⟨e.symm (k,1), congrArg Prod.fst (e.apply_symm_apply (k,1))⟩
  apply hn _ ((MonoidHom.normal_ker φ).map p ps) _ _ ⟨(1,inl v), rfl, rfl⟩
  · rintro _ ⟨⟨k,t⟩, ht, rfl⟩
    change (k,t.right) = (1,1) at ht
    have hk := congrArg Prod.fst ht
    have hr := congrArg Prod.snd ht
    have et : t = inl t.left := SemidirectProduct.ext rfl hr
    rw [← map_pow, Prod.pow_mk, show k = 1 from hk, et, ← map_pow, hp,
        map_one, one_pow, Prod.mk_one_one, map_one]

private theorem left (hn : NoTwo K) (hp : ∀ v : V, v ^ 2 = 1) (hf : TrivialFixed H)
    (e : MulAut (K × GroupOf H)) (k : K) : (e (k,1)).2 = 1 := by
  have ht (x : K) : (e (x,1)).2.right = 1 := by
    apply centralizes
    intro v
    have he : (x,1) * e.symm (1,inl v) = e.symm (1,inl v) * (x,1) := by
      simp [Prod.ext_iff, translation hn hp e.symm v]
    have hm := congrArg e he
    rw [map_mul, map_mul, e.apply_symm_apply] at hm
    exact congrArg Prod.snd hm
  apply affine_centerless hf
  intro t
  obtain ⟨⟨x, y⟩, he⟩ := e.surjective (1,t)
  have he' : t = (e (x,1)).2 * (e (1,y)).2 := by
    rw [← Prod.snd_mul, ← map_mul]
    simp [he]
  have h₁ : (e (k,1)).2 * (e (x,1)).2 = (e (x,1)).2 * (e (k,1)).2 := by
    apply SemidirectProduct.ext <;> simp [ht, mul_comm]
  have h₂ : (e (k,1)).2 * (e (1,y)).2 = (e (1,y)).2 * (e (k,1)).2 := by
    rw [← Prod.snd_mul, ← Prod.snd_mul, ← map_mul, ← map_mul]
    simp
  rw [he', ← mul_assoc, h₁, mul_assoc, h₂, mul_assoc]

noncomputable def split [Finite K] [Finite (GroupOf H)] (hc : Centerless K)
    (hn : NoTwo K) (hp : ∀ v : V, v ^ 2 = 1) (hf : TrivialFixed H) :
    MulAut (K × GroupOf H) ≃* MulAut K × MulAut (GroupOf H) := by
  refine separate (left hn hp hf) ?_
  intro e t
  apply hc
  intro k
  have he : (1,t) * e.symm (k,1) = e.symm (k,1) * (1,t) := by
    simp [Prod.ext_iff, left hn hp hf e.symm k]
  have hm := congrArg e he
  rw [map_mul, map_mul, e.apply_symm_apply] at hm
  exact congrArg Prod.fst hm

end GridTower.Factors

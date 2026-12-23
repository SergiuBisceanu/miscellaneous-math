import GridTower.Factors
import GridTower.Units

/-! # The constant group in the two towers -/

namespace GridTower.Product
open Factors Units
variable {X Y : Type*} [Group X] [Group Y]

private theorem projection {G T : Type*} [Group G] [Group T]
    (hn : NoTwo T) (φ : G →* T) (hs : Function.Surjective φ)
    (P : Subgroup G) (hp : P.Normal) (he : ∀ x ∈ P, φ x ^ 2 = 1)
    (x : G) (hx : x ∈ P) : φ x = 1 := by
  refine hn (P.map φ) (hp.map φ hs) ?_ _ ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact he z hz

theorem noTwo (hx : NoTwo X) (hy : NoTwo Y) : NoTwo (X × Y) := by
  intro P hp h x hxp
  exact Prod.ext (projection hx (MonoidHom.fst X Y) (fun t => ⟨(t,1),rfl⟩) P hp
    (fun p hh => congrArg Prod.fst (h p hh)) x hxp)
    (projection hy (MonoidHom.snd X Y) (fun t => ⟨(1,t),rfl⟩) P hp
    (fun p hh => congrArg Prod.snd (h p hh)) x hxp)

/-- Restrict a character of the product to each factor. -/
def restrictChars : (X × Y →* C 2) ≃* (X →* C 2) × (Y →* C 2) where
  toFun χ := (χ.comp (MonoidHom.inl X Y), χ.comp (MonoidHom.inr X Y))
  invFun p := p.1.coprod p.2
  left_inv χ := by
    refine MonoidHom.ext fun p => ?_
    change χ (p.1,1) * χ (1,p.2) = χ p
    rw [← map_mul]
    simp
  right_inv p := by
    apply Prod.ext <;> apply MonoidHom.ext <;> intro t <;> simp
  map_mul' _ _ := rfl

theorem complete [Finite X] [Finite Y]
    (hx : Function.Bijective (MulAut.conj : X → MulAut X))
    (hy : Function.Bijective (MulAut.conj : Y → MulAut Y))
    (hn : NoTwo Y) (hs : ∀ χ : X →* Y, ∀ x, χ x ^ 2 = 1) :
    Function.Bijective (MulAut.conj : X × Y → MulAut (X × Y)) := by
  have hl (e : MulAut (X × Y)) (x : X) : (e (x,1)).2 = 1 := by
    let φ := (MonoidHom.snd X Y).comp e.toMonoidHom
    refine projection hn φ (fun t => ⟨e.symm (1,t),
      congrArg Prod.snd (e.apply_symm_apply (1,t))⟩) (MonoidHom.snd X Y).ker
      (MonoidHom.normal_ker _) ?_ (x,1) rfl
    rintro ⟨a,b⟩ hb
    change b = 1 at hb
    subst b
    exact hs (φ.comp (MonoidHom.inl X Y)) a
  have hr (e : MulAut (X × Y)) (y : Y) : (e (1,y)).1 = 1 := by
    apply centerless_of_complete hx
    intro x
    have he : (1,y) * e.symm (x,1) = e.symm (x,1) * (1,y) := by
      simp [Prod.ext_iff, hl e.symm x]
    have hm := congrArg e he
    rw [map_mul, map_mul, e.apply_symm_apply] at hm
    exact congrArg Prod.fst hm
  let c := (MulEquiv.ofBijective MulAut.conj hx).prodCongr
    (MulEquiv.ofBijective MulAut.conj hy)
  have he : (MulAut.conj : X × Y → MulAut (X × Y)) =
      (separate hl hr).symm ∘ c := by
    funext p
    apply MulEquiv.ext
    intro q
    rfl
  rw [he]
  exact (separate hl hr).symm.bijective.comp c.bijective

end GridTower.Product

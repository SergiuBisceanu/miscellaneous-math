import GridTower.Iteration
import GridTower.Bridge
import GridTower.Product
import GridTower.Primary

/-! # The common tail, starting with a central involution -/

namespace GridTower
open Units Square

variable {K : Type} [Group K] [Finite K]

/-- Every finite complete K with exactly two independent binary characters
and no nontrivial normal elementary abelian 2-subgroup has this same tail. -/
theorem four_steps (hc : Function.Bijective (MulAut.conj : K → MulAut K))
    (hn : Factors.NoTwo K) (χ : (K →* C 2) ≃* (C 2 × C 2))
    {T : Type} [Group T] (iso : K × F₃ ≃* T) :
    StopsAt (K × C 2) 4 (Nat.card K * 1152) T := by
  letI : Finite F₁ := Nat.finite_of_card_ne_zero (by rw [card_F₁]; decide)
  letI : Finite F₂ := Nat.finite_of_card_ne_zero (by rw [card_F₂]; decide)
  letI : Finite F₃ := Nat.finite_of_card_ne_zero (by rw [card_F₃]; decide)
  let z := Factors.centerless_of_complete hc
  let k := MulEquiv.ofBijective MulAut.conj hc
  let e₁ : MulAut (K × F₁) ≃* K × F₂ :=
    (Factors.split z hn exponent_two trivialFixed₁).trans (k.symm.prodCongr aut_F₁.symm)
  let e₂ : MulAut (K × F₂) ≃* K × F₃ :=
    (Factors.split z hn exponent_two trivialFixed₂).trans (k.symm.prodCongr aut_F₂.symm)
  have h₃ : Function.Bijective (MulAut.conj : K × F₃ → MulAut (K × F₃)) := by
    let a := Factors.split z hn exponent_two trivialFixed₃
    let b := k.prodCongr (MulEquiv.ofBijective MulAut.conj complete_F₃)
    have he : (MulAut.conj : K × F₃ → MulAut (K × F₃)) = a.symm ∘ b := by
      funext x
      apply MulEquiv.ext
      intro y
      rfl
    rw [he]
    exact a.symm.bijective.comp b.bijective
  refine StopsAt.step (Bridge.stepOne hc χ) ?_
  refine StopsAt.step (Bridge.stepTwo hc χ) ?_
  refine StopsAt.step e₁ ?_
  refine StopsAt.last e₂ h₃ ?_ ?_ iso
  · rw [Nat.card_prod, Nat.card_prod, card_F₂, card_F₃]
    exact ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) Nat.card_pos)
  · rw [Nat.card_prod, card_F₃]

/-- The factor left after taking automorphisms of L × C₂ × C₆. -/
abbrev Base (L : Type) [Group L] := MulAut L × MulAut (E 2)

noncomputable def toBase {L : Type} [Group L] [Finite L]
    (hz : Shears.Centerless L)
    (ht : ∀ f : L →* C 2 × C 6, ∀ x, f x = 1) :
    MulAut (L × C 2 × C 6) ≃* Base L × C 2 :=
  (Factors.perfectSplit hz ht).trans <|
    ((MulEquiv.refl _).prodCongr autTwoSix).trans MulEquiv.prodAssoc.symm

end GridTower

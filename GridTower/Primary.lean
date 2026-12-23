import GridTower.Units
import GridTower.Factors
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Primary factors in the second iterate

The binary, ternary and septenary parts have coprime orders. An automorphism
therefore restricts to each part. On the binary part additivity already gives
linearity, so the binary factor has the usual general linear group order.
-/

namespace GridTower.Units

noncomputable section

section Coprime

variable {G H : Type*} [Group G] [Group H]

private lemma cross_eq_one (h : Nat.Coprime (Nat.card G) (Nat.card H))
    (f : G →* H) (x : G) : f x = 1 := by
  apply h.symm.pow_left_bijective.injective
  change (f x) ^ Nat.card G = (1 : H) ^ Nat.card G
  rw [← map_pow, pow_card_eq_one', map_one, one_pow]

/-- Every automorphism of a product of coprime orders acts separately on the factors. -/
def autProdCoprime [Finite G] [Finite H] (h : Nat.Coprime (Nat.card G) (Nat.card H)) :
    MulAut (G × H) ≃* MulAut G × MulAut H := by
  apply Factors.separate
  · intro e x
    exact cross_eq_one h ((MonoidHom.snd G H).comp
      (e.toMonoidHom.comp (MonoidHom.inl G H))) x
  · intro e y
    exact cross_eq_one h.symm ((MonoidHom.fst G H).comp
      (e.toMonoidHom.comp (MonoidHom.inr G H))) y

end Coprime

theorem card_C (n : ℕ) : Nat.card (C n) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

theorem card_E (q : ℕ) : Nat.card (E q) = 2 ^ q := by
  rw [Nat.card_congr (Multiplicative.toAdd (α := Fin q → ZMod 2)),
    Nat.card_fun, Nat.card_fin, Nat.card_zmod]

def aut3 : MulAut (C 3) ≃* C 2 := (autUnits 3).trans unit3

def aut7 : MulAut (C 7) ≃* C 6 :=
  (autUnits 7).trans <|
    cyclicUnits (ZMod.isCyclic_units_prime (by decide)) (Nat.totient_prime (by decide : Nat.Prime 7))

/-- The second iterate for all six direct starts, and the third for their two predecessors. -/
def second (q : ℕ) :
    MulAut (E q × C 3 × C 7) ≃* MulAut (E q) × C 2 × C 6 := by
  have ho : Nat.Coprime (Nat.card (C 3)) (Nat.card (C 7)) := by
    rw [card_C, card_C]
    decide
  have he : Nat.Coprime (Nat.card (E q)) (Nat.card (C 3 × C 7)) := by
    rw [card_E, Nat.card_prod, card_C, card_C]
    exact Nat.Coprime.pow_left q (by decide)
  exact (autProdCoprime he).trans <| (MulEquiv.refl _).prodCongr <|
    (autProdCoprime ho).trans (aut3.prodCongr aut7)

def splitTwoSix : C 2 × C 6 ≃* E 2 × C 3 :=
  ((MulEquiv.refl _).prodCongr (crtCyclic (by decide : Nat.Coprime 2 3))).trans <|
    MulEquiv.prodAssoc.symm.trans <|
      ((MulEquiv.prodMultiplicative _ _).symm.trans twoBits).prodCongr (MulEquiv.refl _)

def autTwoSix : MulAut (C 2 × C 6) ≃* MulAut (E 2) × C 2 :=
  (MulAut.congr splitTwoSix).trans <|
    (autProdCoprime (G := E 2) (H := C 3) (by rw [card_E, card_C]; decide)).trans <|
      (MulEquiv.refl _).prodCongr aut3

private def autAsLinear (q : ℕ) :
    AddAut (Fin q → ZMod 2) ≃* ((Fin q → ZMod 2) ≃ₗ[ZMod 2] (Fin q → ZMod 2)) where
  toFun e := { e with map_smul' := ZMod.map_smul e }
  invFun e := e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- All additive automorphisms of a binary vector space are linear. -/
def autEGL (q : ℕ) : MulAut (E q) ≃* GL (Fin q) (ZMod 2) :=
  (MulAutMultiplicative _).trans <| (autAsLinear q).trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm

theorem card_autE (q : ℕ) :
    Nat.card (MulAut (E q)) = ∏ i : Fin q, (2 ^ q - 2 ^ i.val : ℕ) := by
  rw [Nat.card_congr (autEGL q).toEquiv, Matrix.card_GL_field, ZMod.card]

theorem card_autE2 : Nat.card (MulAut (E 2)) = 6 := by
  rw [card_autE]
  decide

theorem card_autE3 : Nat.card (MulAut (E 3)) = 168 := by
  rw [card_autE]
  decide

theorem card_autE4 : Nat.card (MulAut (E 4)) = 20160 := by
  rw [card_autE]
  decide

end

end GridTower.Units

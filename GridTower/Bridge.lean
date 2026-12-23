import GridTower.Units
import GridTower.Factors
import GridTower.Square

/-!
# From binary characters to the matrix grid

Choose coordinates on the two-dimensional space of binary characters of K.
A homomorphism K → C₂ × C₂ consists of two characters. Writing the two
coordinate rows one above the other produces a matrix. Postcomposition acts
on both columns by the same linear map, which is the left factor of the grid.
-/

namespace GridTower.Bridge

open GridTower.Units GridTower.Square

noncomputable section

variable {K : Type*} [Group K]

private abbrev Bit := C 2
private abbrev Pair := Bit × Bit

private def bits : Pair ≃* E 2 :=
  (MulEquiv.prodMultiplicative _ _).symm.trans twoBits

private def nonzero : Bit := Multiplicative.ofAdd (1 : ZMod 2)

private theorem bit_cases : ∀ x : Bit, x = 1 ∨ x = nonzero := by decide

private theorem bit_end (f : Bit →* Bit) : f = 1 ∨ f = MonoidHom.id Bit := by
  rcases bit_cases (f nonzero) with h | h
  · left
    apply MonoidHom.ext
    intro x
    rcases bit_cases x with rfl | rfl
    · exact map_one f
    · exact h
  · right
    apply MonoidHom.ext
    intro x
    rcases bit_cases x with rfl | rfl
    · exact map_one f
    · exact h

private theorem bit_aut (f : MulAut Bit) : f = 1 := by
  rcases bit_end f.toMonoidHom with h | h
  · have hf : f nonzero = 1 := DFunLike.congr_fun h nonzero
    exact False.elim ((by decide : nonzero ≠ 1) (f.injective (hf.trans (map_one f).symm)))
  · exact MulEquiv.ext fun x => DFunLike.congr_fun h x

private def dropTrivial :
    ((K →* Bit) ⋊[Shears.post K Bit] MulAut Bit) ≃* (K →* Bit) where
  toFun x := x.left
  invFun x := ⟨x, 1⟩
  left_inv x := SemidirectProduct.ext rfl (bit_aut x.right).symm
  right_inv _ := rfl
  map_mul' x y := by
    change x.left * Shears.post K Bit x.right y.left = x.left * y.left
    rw [bit_aut x.right, map_one, MulAut.one_apply]

/-- With one central bit, the two binary characters give exactly two central bits
in the automorphism group. -/
def stepOne (h : Function.Bijective (MulAut.conj : K → MulAut K))
    (e : (K →* C 2) ≃* (C 2 × C 2)) : MulAut (K × C 2) ≃* K × E 2 :=
  (Shears.split (Factors.centerless_of_complete h) (Shears.inner_invariant h.2)).trans <|
    (MulEquiv.ofBijective MulAut.conj h).symm.prodCongr (dropTrivial.trans (e.trans bits))

private def fst : Pair →* Bit := MonoidHom.fst _ _
private def snd : Pair →* Bit := MonoidHom.snd _ _

private def rows : (K →* Pair) ≃* (K →* Bit) × (K →* Bit) where
  toFun f := (fst.comp f, snd.comp f)
  invFun x := x.1.prod x.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- A binary linear functional on the character space commutes with either
endomorphism of the two-element group. -/
private theorem unary (p : (K →* Bit) →* Bit) (f : Bit →* Bit) (χ : K →* Bit) :
    p (f.comp χ) = f (p χ) := by
  rcases bit_end f with rfl | rfl
  · exact map_one p
  · rfl

private def column (p : (K →* Bit) →* Bit) (f : K →* Pair) : Pair :=
  (p (fst.comp f), p (snd.comp f))

private theorem binary (p : (K →* Bit) →* Bit) (r : Pair →* Bit) (f : K →* Pair) :
    p (r.comp f) = r (column p f) := by
  let a := r.comp (MonoidHom.inl Bit Bit)
  let b := r.comp (MonoidHom.inr Bit Bit)
  have he (x : Pair) : r x = a x.1 * b x.2 := by
    change r x = r (x.1, 1) * r (1, x.2)
    rw [← map_mul]
    simp
  have hf : r.comp f = a.comp (fst.comp f) * b.comp (snd.comp f) :=
    MonoidHom.ext fun x => he (f x)
  rw [hf, map_mul, unary, unary]
  exact (he (column p f)).symm

private theorem column_post (p : (K →* Bit) →* Bit) (g : MulAut Pair) (f : K →* Pair) :
    column p (Shears.post K Pair g f) = g (column p f) :=
  Prod.ext (binary p (fst.comp g.toMonoidHom) f) (binary p (snd.comp g.toMonoidHom) f)

private def columns (e : (K →* Bit) ≃* Pair) : (K →* Pair) ≃* Pair × Pair :=
  rows.trans ((e.prodCongr e).trans (MulEquiv.prodProdProdComm _ _ _ _))

private theorem columns_post (e : (K →* Bit) ≃* Pair) (g : MulAut Pair) (f : K →* Pair) :
    columns e (Shears.post K Pair g f) = (g.prodCongr g) (columns e f) :=
  Prod.ext (column_post (fst.comp e.toMonoidHom) g f) (column_post (snd.comp e.toMonoidHom) g f)

private def asVector : Pair ≃* Multiplicative Grid.W :=
  (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm

private def asMatrix : Pair × Pair ≃* U :=
  (asVector.prodCongr asVector).trans (MulEquiv.prodMultiplicative _ _).symm

private def diagonal : MulAut Pair ≃* lin Grid.A :=
  (MulAut.congr asVector).trans <| (MulAutMultiplicative Grid.W).trans <|
    Grid.diagonalEquiv.trans (linEquiv Grid.A).symm

private theorem action (g : MulAut Pair) (x : Pair × Pair) :
    asMatrix ((g.prodCongr g) x) = (diagonal g).val (asMatrix x) := rfl

private def gridFactor (e : (K →* Bit) ≃* Pair) :
    ((K →* Pair) ⋊[Shears.post K Pair] MulAut Pair) ≃* F₁ :=
  SemidirectProduct.congr ((columns e).trans asMatrix) diagonal (by
    intro g
    apply MulEquiv.ext
    intro f
    change asMatrix (columns e (Shears.post K Pair g f)) = (diagonal g).val (asMatrix (columns e f))
    rw [columns_post, action])

/-- Two central bits give the affine group on the binary matrix grid with
simultaneous action on its columns. -/
def stepTwo (h : Function.Bijective (MulAut.conj : K → MulAut K))
    (e : (K →* C 2) ≃* (C 2 × C 2)) : MulAut (K × E 2) ≃* K × F₁ :=
  (MulAut.congr ((MulEquiv.refl K).prodCongr bits.symm)).trans <|
    (Shears.split (Factors.centerless_of_complete h) (Shears.inner_invariant h.2)).trans <|
      (MulEquiv.ofBijective MulAut.conj h).symm.prodCongr (gridFactor e)

end

end GridTower.Bridge

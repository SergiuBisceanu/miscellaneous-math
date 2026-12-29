import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Ring.GeomSum

/-!
# A conditional Fourier inversion theorem

We work in ordinary categories, as one can do after passage to homotopy categories.
The hypotheses for inversion are recorded in `Translation`, `Calculus` and `Character`.
In particular this file does not construct a six-operation formalism or a motive.

The notation for coefficients of phases uses integers, so the same diagram works
in either characteristic. The graph is parametrized by z ↦ (-z,z).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

namespace Interpolation.Fourier

universe u v w

/-- If the sum of all p powers is zero, the difference z − 1 divides p.
This also works for coefficient rings with zero divisors. -/
theorem deckUnit {R : Type w} [CommRing R] {p : ℕ} {z : R}
    (hu : IsUnit (p : R)) (hz : ∑ i ∈ Finset.range p, z ^ i = 0) :
    IsUnit (z - 1) := by
  apply isUnit_of_dvd_unit _ hu
  have h : z - 1 ∣ ∑ i ∈ Finset.range p, (z ^ i - 1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one z i
  rw [Finset.sum_sub_distrib, hz, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at h
  exact dvd_neg.mp h

/-- For an integral domain it is enough to give a nontrivial p-th root. -/
theorem rootUnit {R : Type w} [CommRing R] [IsDomain R] {p : ℕ} {z : R}
    (hu : IsUnit (p : R)) (hz : z ^ p = 1) (hne : z ≠ 1) : IsUnit (z - 1) := by
  apply deckUnit hu
  have e := mul_geom_sum z p
  rw [hz, sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

section Contraction

variable {B C D E : Type u} [Category.{v} B] [Category.{v} C]
    [Category.{v} D] [Category.{v} E] [MonoidalCategory B] [MonoidalCategory D]

/-- A contraction on free motives. The interval I has invertible augmentation
by ball invariance. The homotopy is multiplication by a disc parameter
in the logarithm application. -/
structure Contraction (X : B) where
  I : B
  collapse : I ≅ 𝟙_ B
  start : 𝟙_ B ⟶ I
  finish : 𝟙_ B ⟶ I
  t₀ : start ≫ collapse.hom = 𝟙 _
  t₁ : finish ≫ collapse.hom = 𝟙 _
  augment : X ⟶ 𝟙_ B
  point : 𝟙_ B ⟶ X
  section_eq : point ≫ augment = 𝟙 _
  homotopy : I ⊗ X ⟶ X
  initial : (λ_ X).inv ≫ (start ⊗ₘ 𝟙 X) ≫ homotopy = augment ≫ point
  terminal : (λ_ X).inv ≫ (finish ⊗ₘ 𝟙 X) ≫ homotopy = 𝟙 X

def Contraction.iso {X : B} (h : Contraction X) : X ≅ 𝟙_ B where
  hom := h.augment
  inv := h.point
  hom_inv_id := by
    have e : h.start = h.finish := (cancel_mono h.collapse.hom).mp (h.t₀.trans h.t₁.symm)
    rw [← h.initial, e, h.terminal]
  inv_hom_id := h.section_eq

/-- The projection formula for q♯ and its compatibility with the counit turn
the contraction into full faithfulness of pullback. -/
noncomputable def fullFromContraction {q : B ⥤ D} {sharp : D ⥤ B} (adj : sharp ⊣ q)
    (h : Contraction (sharp.obj (𝟙_ D)))
    (pf : ∀ M, sharp.obj (q.obj M) ≅ sharp.obj (𝟙_ D) ⊗ M)
    (compat : ∀ M, adj.counit.app M =
      (pf M).hom ≫ (h.augment ⊗ₘ 𝟙 M) ≫ (λ_ M).hom) :
    q.FullyFaithful := by
  letI : ∀ M, IsIso (adj.counit.app M) := fun M => by
    rw [compat M]
    exact (show IsIso ((pf M ≪≫ (h.iso ⊗ᵢ Iso.refl M) ≪≫ λ_ M).hom) from inferInstance)
  letI := NatIso.isIso_of_isIso_app adj.counit
  exact adj.fullyFaithfulROfIsIsoCounit

variable [MonoidalCategory E]

/-- The relative translation isomorphism before a trivialization is chosen.
The projection and base change assumptions apply to arbitrary objects. -/
def translateIntegral (integral : C ⥤ B) (q : B ⥤ D)
    (pull : C ⥤ E) (param : D ⥤ E) (integrate : E ⥤ D)
    (shift : E ≌ E) (bc : pull ⋙ integrate ≅ integral ⋙ q)
    (substitution : shift.functor ⋙ integrate ≅ integrate)
    (pf : ∀ W L, integrate.obj (W ⊗ param.obj L) ≅ integrate.obj W ⊗ L)
    (χ : C) (L : D) (add : shift.functor.obj (pull.obj χ) ≅ pull.obj χ ⊗ param.obj L) :
    q.obj (integral.obj χ) ≅ q.obj (integral.obj χ) ⊗ L :=
  (bc.app χ).symm ≪≫ (substitution.app _).symm ≪≫ integrate.mapIso add ≪≫
    pf _ _ ≪≫ (bc.app χ ⊗ᵢ Iso.refl L)

end Contraction

section Homotopy

variable {B D : Type u} [Category.{v} B] [Category.{v} D]

/-- Pull a family of endomorphisms back to a section, using the given splitting. -/
def evaluate {q : B ⥤ D} (s : D ⥤ B) (e : q ⋙ s ≅ 𝟭 B)
    {M : B} (f : q.obj M ⟶ q.obj M) : M ⟶ M :=
  (e.app M).inv ≫ s.map f ≫ (e.app M).hom

/-- Fullness of pullback suffices. No choice of a preferred section is needed. -/
theorem evaluation_eq (q : B ⥤ D) [q.Full] (s t : D ⥤ B)
    (e : q ⋙ s ≅ 𝟭 B) (d : q ⋙ t ≅ 𝟭 B) {M : B}
    (f : q.obj M ⟶ q.obj M) : evaluate s e f = evaluate t d f := by
  obtain ⟨g, rfl⟩ := q.map_surjective f
  exact (NatIso.naturality_1 e g).trans (NatIso.naturality_1 d g).symm

variable [Preadditive B] {R : Type w} [CommRing R] [Linear R B]

/-- A fixed scalar on an isomorphism forces the source to vanish if the
difference between that scalar and one is a unit. -/
theorem scalar_fixed {M N : B} (f : M ≅ N) (z : R) (u : IsUnit (z - 1))
    (h : f.hom = z • f.hom) : IsZero M := by
  have hf : f.hom = 0 := by
    apply u.smul_eq_zero.mp
    rw [sub_smul, one_smul, ← h, sub_self]
  rw [IsZero.iff_id_eq_zero, ← f.hom_inv_id, hf, zero_comp]

/-- Geometric input for the integral M. In applications q is pullback to the
domain of the logarithm and s,t are restriction at two kernel sections.
The translation isomorphism goes from q*M to N = q*M ⊗ L*χ. The two
restrictions of translation agree. The trivialization of the last factor
changes by the deck scalar z.

The field `full` can be supplied by `(fullFromContraction ...).full`. For
`N = q*M ⊗ L`, the field `translate` can be supplied by `translateIntegral`
and `trivialize` by tensoring the chosen trivialization of L with q*M.
We record the two endpoint compatibilities as separate hypotheses. -/
structure Translation (M : B) (D : Type u) [Category.{v} D] (z : R) where
  q : B ⥤ D
  full : q.Full
  s : D ⥤ B
  t : D ⥤ B
  e : q ⋙ s ≅ 𝟭 B
  d : q ⋙ t ≅ 𝟭 B
  N : D
  translate : q.obj M ≅ N
  trivialize : N ≅ q.obj M
  identify : s.obj N ≅ t.obj N
  sameTranslation : (e.app M).inv ≫ s.map translate.hom ≫ identify.hom =
    (d.app M).inv ≫ t.map translate.hom
  deck : identify.hom ≫ t.map trivialize.hom ≫ (d.app M).hom =
    z • (s.map trivialize.hom ≫ (e.app M).hom)

theorem Translation.vanish {M : B} {z : R} (h : Translation M D z)
    (u : IsUnit (z - 1)) : IsZero M := by
  letI : h.q.Full := h.full
  let f := h.translate ≪≫ h.trivialize
  let g : M ≅ M := (h.e.app M).symm ≪≫ h.s.mapIso f ≪≫ h.e.app M
  apply scalar_fixed g z u
  change evaluate h.s h.e f.hom = z • evaluate h.s h.e f.hom
  refine (evaluation_eq h.q h.s h.t h.e h.d f.hom).trans ?_
  dsimp only [evaluate, f, Iso.trans_hom]
  rw [h.s.map_comp, h.t.map_comp, Category.assoc, Category.assoc]
  rw [← Category.assoc (h.d.app M).inv, ← h.sameTranslation]
  rw [Category.assoc, Category.assoc, h.deck, Linear.comp_smul, Linear.comp_smul]

end Homotopy

section Equivalence

variable {C : Type u} [Category.{v} C]

theorem equivalence_of_square (F : C ⥤ C) [(F ⋙ F).IsEquivalence] :
    F.IsEquivalence := by
  letI : F.Faithful := Functor.Faithful.of_comp F F
  letI : F.Full := Functor.Full.of_comp_faithful F F
  letI : F.EssSurj := Functor.essSurj_of_comp_fully_faithful F F
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable [MonoidalCategory C]

/-- An invertible Thom object induces an autoequivalence. -/
theorem tensor_equivalence (T S : C)
    (e : T ⊗ S ≅ 𝟙_ C) (d : S ⊗ T ≅ 𝟙_ C) : (tensorRight T).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorRight S)
    ((tensorRightTensor T S).symm ≪≫ (tensoringRight C).mapIso e ≪≫ rightUnitorNatIso C).symm
    ((tensorRightTensor S T).symm ≪≫ (tensoringRight C).mapIso d ≪≫ rightUnitorNatIso C)

end Equivalence

section Kernels

variable {B C K T U V : Type u}
  [Category.{v} B] [Category.{v} C] [Category.{v} K]
  [Category.{v} T] [Category.{v} U] [Category.{v} V]
  [Preadditive B] [HasZeroMorphisms U] [MonoidalCategory C] [MonoidalCategory T]

/-- A fragment of the kernel calculus.

* B is the base category, C the line, K the plane, T the triple product.
* U is the open x + z ≠ 0 in the plane, V its product with the y-line.
* `middle` integrates out y, `openInt` and `graphInt` are its two base changes.
* `pair a` is pullback along (x,y) ↦ axy.
* `phase a b` is pullback along (x,y,z) ↦ (ax+bz)y.
* `scale` is pullback along (x,y,z) ↦ (x,(x+z)y,z) on V.

The comparison maps involve arbitrary kernels or arbitrary sheaves on the line.
The support axiom is the closed-support consequence of excision. -/
structure Calculus (B C K T U V : Type u)
    [Category.{v} B] [Category.{v} C] [Category.{v} K]
    [Category.{v} T] [Category.{v} U] [Category.{v} V]
    [Preadditive B] [HasZeroMorphisms U] [MonoidalCategory C] [MonoidalCategory T] where
  integral : C ⥤ B
  constant : B ⥤ C
  atZero : C ⥤ B
  pair : ℤ → C ⥤ K
  phase : ℤ → ℤ → C ⥤ T
  left : K ⥤ T
  right : K ⥤ T
  leftPair : ∀ a, pair a ⋙ left ≅ phase a 0
  rightPair : ∀ b, pair b ⋙ right ≅ phase 0 b
  middle : T ⥤ K
  act : K ⥤ C ⥤ C
  fubini : ∀ P Q, act.obj P ⋙ act.obj Q ≅
    act.obj (middle.obj (left.obj P ⊗ right.obj Q))
  restrictOpen : K ⥤ U
  openTriple : T ⥤ V
  openInt : V ⥤ U
  openY : C ⥤ V
  openConst : B ⥤ U
  zeroPreserved : openConst.PreservesZeroMorphisms
  openBC : middle ⋙ restrictOpen ≅ openTriple ⋙ openInt
  openLineBC : openY ⋙ openInt ≅ integral ⋙ openConst
  scale : V ≌ V
  scalePhase : phase 1 1 ⋙ openTriple ≅ openY ⋙ scale.functor
  substitution : scale.functor ⋙ openInt ≅ openInt
  restrictGraph : K ⥤ C
  graphTriple : T ⥤ K
  graphInt : K ⥤ C
  graphY : C ⥤ K
  graphBC : middle ⋙ restrictGraph ≅ graphTriple ⋙ graphInt
  graphLineBC : graphY ⋙ graphInt ≅ integral ⋙ constant
  graphPhase : ∀ a b, phase a b ⋙ graphTriple ≅ pair (b - a)
  zeroPair : pair 0 ≅ atZero ⋙ constant ⋙ graphY
  graphPush : C ⥤ K
  support : ∀ J, IsZero (restrictOpen.obj J) → (J ≅ graphPush.obj (restrictGraph.obj J))
  reflect : C ≌ C
  graphAction : ∀ L, act.obj (graphPush.obj L) ≅ reflect.functor ⋙ tensorRight L

namespace Calculus

variable (A : Calculus B C K T U V)

/-- The only identities from the additive character used in convolution. -/
structure Character (χ : C) where
  add : ∀ a b c d, (A.phase a b).obj χ ⊗ (A.phase c d).obj χ ≅
    (A.phase (a + c) (b + d)).obj χ
  normalized : A.constant.obj (A.atZero.obj χ) ≅ 𝟙_ C

/-- The Thom object on the line. In usual motivic notation this is 1(-1)[-2]. -/
def thom : C := A.constant.obj (A.integral.obj (𝟙_ C))

/-- The unshifted transform. -/
def transform (χ : C) : C ⥤ C := A.act.obj ((A.pair 1).obj χ)

/-- Integral of the combined phase over the middle variable. -/
def combined (χ : C) : K := A.middle.obj ((A.phase 1 1).obj χ)

variable {χ : C}

/-- Compose two transforms, use Fubini, and add the two phases. -/
def combine (h : A.Character χ) :
    A.transform χ ⋙ A.transform χ ≅ A.act.obj (A.combined χ) :=
  A.fubini _ _ ≪≫ A.act.mapIso (A.middle.mapIso
    (((A.leftPair 1).app χ ⊗ᵢ (A.rightPair 1).app χ) ≪≫
      (by simpa only [add_zero, zero_add] using h.add 1 0 0 1 :
        (A.phase 1 0).obj χ ⊗ (A.phase 0 1).obj χ ≅ (A.phase 1 1).obj χ)))

/-- Away from the graph of negation, scaling the middle variable reduces
the integral to a constant family of copies of the character integral. -/
def offGraph (χ : C) :
    A.restrictOpen.obj (A.combined χ) ≅ A.openConst.obj (A.integral.obj χ) :=
  A.openBC.app _ ≪≫ A.openInt.mapIso (A.scalePhase.app χ) ≪≫
    A.substitution.app (A.openY.obj χ) ≪≫ A.openLineBC.app χ

/-- On the graph the phase cancels. No change of variable is used there. -/
def onGraph (h : A.Character χ) :
    A.restrictGraph.obj (A.combined χ) ≅ A.thom :=
  A.graphBC.app _ ≪≫ A.graphInt.mapIso
    ((A.graphPhase 1 1).app χ ≪≫
      (by simpa only [sub_self] using A.zeroPair.app χ :
        (A.pair (1 - 1)).obj χ ≅ A.graphY.obj (A.constant.obj (A.atZero.obj χ))) ≪≫
      A.graphY.mapIso h.normalized) ≪≫ A.graphLineBC.app _

/-- Excision recovers the global kernel from the zero integral and the graph. -/
def supported (h : A.Character χ) (vanish : IsZero (A.integral.obj χ)) :
    A.combined χ ≅ A.graphPush.obj A.thom := by
  letI : A.openConst.PreservesZeroMorphisms := A.zeroPreserved
  have off := (A.openConst.map_isZero vanish).of_iso (A.offGraph χ)
  exact A.support _ off ≪≫ A.graphPush.mapIso (A.onGraph h)

/-- Fourier inversion, as a natural isomorphism of endofunctors. -/
def inversion (h : A.Character χ) (vanish : IsZero (A.integral.obj χ)) :
    A.transform χ ⋙ A.transform χ ≅ A.reflect.functor ⋙ tensorRight A.thom :=
  A.combine h ≪≫ A.act.mapIso (A.supported h vanish) ≪≫ A.graphAction _

variable {D : Type u} [Category.{v} D] {R : Type w} [CommRing R] [Linear R B]

/-- The vanishing used by inversion follows from translation along the ball. -/
def inversionOfTranslation (h : A.Character χ) {z : R}
    (tr : Translation (A.integral.obj χ) D z) (u : IsUnit (z - 1)) :
    A.transform χ ⋙ A.transform χ ≅ A.reflect.functor ⋙ tensorRight A.thom :=
  A.inversion h (tr.vanish u)

/-- Invertibility of the Thom object upgrades inversion to an equivalence. -/
theorem fourierEquivalence (h : A.Character χ) {z : R}
    (tr : Translation (A.integral.obj χ) D z) (u : IsUnit (z - 1))
    (S : C) (e : A.thom ⊗ S ≅ 𝟙_ C) (d : S ⊗ A.thom ≅ 𝟙_ C) :
    (A.transform χ).IsEquivalence := by
  letI := tensor_equivalence A.thom S e d
  letI := Functor.isEquivalence_of_iso (A.inversionOfTranslation h tr u).symm
  exact equivalence_of_square _

/-- In particular, for cyclotomic coefficients the scalar unit condition follows
from inverting p. Neither character orthogonality nor inversion is a hypothesis. -/
theorem cyclotomicEquivalence [IsDomain R] (h : A.Character χ)
    {z : R} {p : ℕ} (tr : Translation (A.integral.obj χ) D z)
    (hu : IsUnit (p : R)) (hz : z ^ p = 1) (hne : z ≠ 1)
    (S : C) (e : A.thom ⊗ S ≅ 𝟙_ C) (d : S ⊗ A.thom ≅ 𝟙_ C) :
    (A.transform χ).IsEquivalence :=
  A.fourierEquivalence h tr (rootUnit hu hz hne) S e d

end Calculus
end Kernels
end Interpolation.Fourier

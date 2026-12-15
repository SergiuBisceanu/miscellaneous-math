import TriangularFiniteness.Truncated

/-! Theorem B in terms of actual projective matrix groups. The arithmetic
    test left open at this stage is hyperbolicity of the three orders
    in the indicated reductions. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Local MatrixTools

variable {G J : Type} [Group G]

theorem Projective.trivial_iff {R : Type} [CommRing R] (X : Linear R) :
    Projective.mk R X = 1 ↔ X.val.b = 0 ∧ X.val.c = 0 ∧ X.val.a = X.val.d := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff _).mp h
    subst X
    change (scale (u : R) idm).b = 0 ∧ (scale (u : R) idm).c = 0 ∧
      (scale (u : R) idm).a = (scale (u : R) idm).d
    simp [scale,idm]
  rintro ⟨hb,hc,ha⟩
  have hd : IsUnit X.val.d := by
    have H := X.det
    rw [Mat.det,ha,hc,mul_zero,sub_zero] at H
    exact (IsUnit.mul_iff.mp H).1
  have he : X = Linear.scalar R hd.unit := by
    apply Linear.inj
    change X.val = scale (hd.unit : R) idm
    rw [IsUnit.unit_spec]
    generalize X.val = A at *
    cases A
    simp_all only [scale,idm,mul_one,mul_zero]
  rw [he,Projective.scalar_trivial]

namespace Truncated

variable (A : Truncated G)

def depth : ℕ := if A.V.q ≤ 5 then 3 else 1

abbrev TestRing := A.R ⧸ A.V.level A.depth

def red : G →* Projective A.TestRing :=
  (Projective.reduce (Ideal.Quotient.mk _)).comp A.proj

theorem scalar (g : G) (h : A.depth ≤ A.V.scalarDepth (A.place.T g)) :
    A.red g = 1 := by
  let X := A.lift g
  let f := Ideal.Quotient.mk (A.V.level A.depth)
  change Projective.reduce f (A.proj g) = 1
  rw [← A.lift_spec,Projective.reduce_mk,Projective.trivial_iff]
  change A.depth ≤ min (A.V.v X.val.b) (min (A.V.v X.val.c) (A.V.v (X.val.a-X.val.d))) at h
  change f X.val.b = 0 ∧ f X.val.c = 0 ∧ f X.val.a = f X.val.d
  have H (x) (hx : A.depth ≤ A.V.v x) : f x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((min_le_left _ _).trans hx)
  exact ⟨H _ (by omega),H _ (by omega),sub_eq_zero.mp (by rw [← map_sub]; exact H _ (by omega))⟩

def Hyperbolic (t : Fin 3 → G) : Prop :=
  (∑ i, 1 / (orderOf (A.red (t i)) : ℝ)) < 1

def test (t : Fin 3 → G) (h : A.Hyperbolic t) : Test A.place t where
  Q := Projective A.TestRing
  reduce := A.red
  scalar := A.scalar
  hyp := h

end Truncated

/-- Hypotheses phrased only in terms of the rings, projections and generators.
    Test orders only where the ring reaches the required depth. -/
structure MatrixTriple (D : J → Truncated G) (t : Fin 3 → G) : Prop where
  faithful : ∀ g h : G, (∀ j, (D j).proj g = (D j).proj h) → g = h
  supported : ∀ k (s : SL (D k).R), ∃ g : G,
    (D k).proj g = (D k).special s ∧ ∀ j, j ≠ k → (D j).proj g = 1
  product : t 0 * t 1 * t 2 = 1
  gen : Subgroup.closure (Set.range t) = ⊤
  hyperbolic : ∀ j, (D j).depth ≤ (D j).V.e → (D j).Hyperbolic t

namespace MatrixTriple

variable {D : J → Truncated G} {t : Fin 3 → G} (H : MatrixTriple D t)

def full : FullTriple (Truncated.places D) t where
  image := {
    faithful := H.faithful
    supported := by
      intro k s
      obtain ⟨g,hg,h⟩ := H.supported k s
      exact ⟨g,hg.trans ((D k).cls_special s).symm,h⟩ }
  product := H.product
  gen := H.gen
  tests := {
    line := Truncated.line D
    test := by
      intro j hj
      apply (D j).test t
      apply H.hyperbolic j
      change 5 < (D j).V.q ∨ 3 ≤ (D j).V.e at hj
      have := (D j).V.length_pos
      unfold Truncated.depth
      split_ifs <;> omega }

include H in
theorem degree_bound [Fintype J] (A : Action G) (g : ℕ) (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) :=
  H.full.degree_bound A g rh

theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Truncated H}
      {x : Fin 3 → H}, MatrixTriple F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - B * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 := by
  obtain ⟨B,hB,bound⟩ := FullTriple.genus_bound ε he
  exact ⟨B,hB,fun {_ _} _ _ {_ _} M => bound M.full⟩

theorem finite_markings (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Truncated H) (x : Fin 3 → H) (_ : MatrixTriple F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} := by
  apply (FullTriple.finite_markings g).subset
  rintro p ⟨H,I,hg,hi,F,x,d,A,h,hle,rh,rfl⟩
  exact ⟨H,I,hg,hi,Truncated.places F,x,d.full,A,h,hle,rh,rfl⟩

end MatrixTriple
end
end TriangularFiniteness.ProductAction

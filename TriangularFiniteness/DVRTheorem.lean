import TriangularFiniteness.DVRDepth

/-! Theorem B over an arbitrary finite collection of DVRs with finite
    residue fields. The only external facts used at this interface
    are TriangleAlternative and the cycle formula for the genus. -/
namespace TriangularFiniteness.ProductAction.DVR
noncomputable section
open scoped Classical
open IsLocalRing

/-- A DVR and a positive length. -/
structure Level where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [finite : Finite (R ⧸ maximalIdeal R)]
  e : ℕ
  positive : 0 < e

attribute [instance] Level.ring Level.domain Level.dvr Level.finite

abbrev Level.ringAt (A : Level) := RingAt A.R A.e

variable {G J : Type} [Group G]

/-- Joint embedding into the product, containment of every supported
    special class, and the prescribed generating triple. -/
structure Data (L : J → Level) (t : Fin 3 → G) where
  ρ : G →* ∀ j, Projective (L j).ringAt
  faithful : Function.Injective ρ
  supported : ∀ j (s : SL (L j).ringAt), ∃ g,
    ρ g j = Projective.mk _ (Linear.special s) ∧ ∀ k, k ≠ j → ρ g k = 1
  product : t 0 * t 1 * t 2 = 1
  gen : Subgroup.closure (Set.range t) = ⊤

namespace Data

variable {L : J → Level} {t : Fin 3 → G} (D : Data L t)

def factors (j : J) : Truncated G :=
  coordinate (R := (L j).R) (L j).positive {
    toFun := fun g => D.ρ g j
    map_one' := by rw [map_one]; rfl
    map_mul' := by intros; rw [map_mul]; rfl }

theorem triple : ProductTriple D.factors t where
  faithful _ _ he := D.faithful (funext he)
  supported := D.supported
  product := D.product
  gen := D.gen

include D in
theorem degree_bound [Fintype J] (alt : TriangleAlternative) (A : Action G)
    (g : ℕ) (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) :=
  D.triple.degree_bound alt A g rh

theorem genus_bound (alt : TriangleAlternative) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Level}
      {x : Fin 3 → H}, Data F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - B * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 := by
  obtain ⟨B,hB,bound⟩ := ProductTriple.genus_bound alt ε he
  exact ⟨B,hB,fun {_ _} _ _ {_ _} M => bound M.triple⟩

theorem finite_markings (alt : TriangleAlternative) (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Level) (x : Fin 3 → H) (_ : Data F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} := by
  apply (ProductTriple.finite_markings alt g).subset
  rintro p ⟨H,I,hg,hi,F,x,d,A,h,hle,rh,rfl⟩
  exact ⟨H,I,hg,hi,d.factors,x,d.triple,A,h,hle,rh,rfl⟩

end Data
end
end TriangularFiniteness.ProductAction.DVR

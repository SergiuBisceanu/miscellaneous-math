import FourteenCovers.CosetClassification
import FourteenCovers.CosetPoles
import FourteenCovers.SphereOrbits

/-!
## Recovering the square-level identities from coset permutations

The diagram consists of ordinary transitive actions on finite sets of
letters. Two deck groups act on an intermediate action Y. The translation
quotient R lies below the icosahedral action, and the rotation quotient
is the square-level action. Only the incidence of the surviving vertices
with translation stabilizers is needed in addition to the diagram.
-/

namespace FourteenCovers.Coset
open TriangularFiniteness.ProductAction Lifting AllLevels
noncomputable section

variable {G : Type} [Group G] {K B U A D : Type*} [Field K] [CommRing B]
  [Algebra K B] [AddCommGroup U] [Module K U] [Group A] [Group D]
  {q : Square.RotationImage A D} {ρ : D →* Module.End K U}
  {ax : Axes K B} {u : V B →ₗ[K] U}

/-- The two intermediate regular projections on letters and the marked
branch fibres. All four point sets are calculated as sets of cycles. -/
structure Diagram (s : Square.SignedAction q ρ ax u) (t : Fin 3 → G)
    (klein target : Action G) where
  Y : Action G
  R : Action G
  [translation : AddAction U (Points Y t)]
  [rotation : MulAction D (Points Y t)]
  [baseRotation : MulAction D (Points R t)]
  base : Projection klein R
  T : letI := translations U (Points Y t)
      Deck (Multiplicative U) Y R t
  P : Deck D Y target t
  S : Symmetry D R t
  compatible : ∀ (d : D) (x : Fin Y.n), T.map (P.move d x) = S.move d (T.map x)
  normal : ∀ (d : D) (v : U) (x : Fin Y.n),
    P.move d (T.move (Multiplicative.ofAdd v) x) =
      T.move (Multiplicative.ofAdd (ρ d v)) (P.move d x)
  mark : s.Orbits ↪ Points R t
  action : ∀ d : D, ∀ b, mark (d • b) = d • mark b
  inertia : ∀ (y : Points Y t) (v : U), v +ᵥ y = y ↔
    v = 0 ∨ ∃ b, T.onPoints t y = mark b ∧ ∃ c : K, c • s.branches.label b = v

namespace Diagram
variable {s : Square.SignedAction q ρ ax u} {t : Fin 3 → G}
  {X Z : Action G} (M : Diagram s t X Z)

theorem base_zero (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (sphere : TheoremB.genus X t = 0) : TheoremB.genus M.R t = 0 := by
  have he := M.base.genus_le t prod gen
  rw [sphere,Nat.cast_zero] at he
  by_contra hn
  have : 0 ≤ (M.base.degree : ℤ) * (2 * (TheoremB.genus M.R t : ℤ) - 2) :=
    mul_nonneg (by omega) (by omega)
  omega

def cover (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (sphere : TheoremB.genus X t = 0) :
    letI := M.translation
    letI := M.rotation
    letI := M.baseRotation
    Square.Cover s.branches (Points M.Y t) (Points M.R t) := by
  letI := M.translation
  letI := M.rotation
  letI := M.baseRotation
  letI := translations U (Points M.Y t)
  refine {
    proj := M.T.onPoints t
    onto := M.T.points_onto
    preserve := ?_
    transitive := ?_
    equivariant := ?_
    normal := ?_
    mark := M.mark
    action := M.action
    inertia := M.inertia
    poles := ?_ }
  · intro v y
    exact (M.T.points_exact _ _).mpr ⟨Multiplicative.ofAdd v, rfl⟩
  · intro y z h
    obtain ⟨a,ha⟩ := (M.T.points_exact z y).mp h.symm
    exact ⟨a.toAdd,ha⟩
  · intro d y
    obtain ⟨i,x,rfl⟩ := point_surj y
    rw [M.P.compatible, M.T.on_point, M.T.on_point, M.S.compatible, M.compatible]
  · intro d v y
    obtain ⟨i,x,rfl⟩ := point_surj y
    change d • (Multiplicative.ofAdd v • point M.Y t i x) =
      Multiplicative.ofAdd (ρ d v) • d • point M.Y t i x
    rw [M.T.compatible, M.P.compatible, M.P.compatible, M.T.compatible, M.normal]
  · intro d hd
    apply M.S.poles prod gen (M.base_zero prod gen sphere)
    rcases q.orders d with h | h | h | h
    · exact (hd (orderOf_eq_one_iff.mp h)).elim
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

variable [IsSimpleGroup A] [Finite A] [Finite D] [Finite K] [FiniteDimensional K U]
  {p : ℕ} [CharP K p] {W : Type*} [Group W]

/-- Supply all the numerical square-level data from the permutation
diagram, including both Euler identities and the two-pole property. -/
def squareData (F : Filtration W B) (H : Subgroup W) (hp : Nat.card K = p)
    (hp' : 7 ≤ p) (faith : Function.Injective ρ) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) (sphere : TheoremB.genus X t = 0)
    (h : u ≠ 0) (layer : ∀ x ∈ F.P 1, x ∈ H ↔ u (F.coeff 1 x) = 0) :
    SquareData F H ax u p (Nat.card s.Orbits) (Nat.card D) (TheoremB.genus Z t) := by
  letI := M.translation
  letI := M.rotation
  letI := M.baseRotation
  haveI : Finite U := Module.finite_of_finite K
  let e := Classical.choice (incidence M.T M.P prod gen (M.base_zero prod gen sphere))
  exact s.squareData (M.cover prod gen sphere) F H hp hp' faith e h layer

/-- No diagram is needed in the residual case. -/
def ofNonzero (geom : u ≠ 0 → Diagram s t X Z)
    (F : Filtration W B) (H : Subgroup W) (hp : Nat.card K = p)
    (hp' : 7 ≤ p) (faith : Function.Injective ρ) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤) (sphere : TheoremB.genus X t = 0)
    (layer : ∀ x ∈ F.P 1, x ∈ H ↔ u (F.coeff 1 x) = 0) :
    SquareData F H ax u p (Nat.card s.Orbits) (Nat.card D) (TheoremB.genus Z t) := by
  classical
  by_cases h : u = 0
  · have hh : F.P 1 ≤ H := fun x hx => (layer x hx).mpr (by rw [h]; rfl)
    exact ⟨layer,s.branches.vertex_images s.labels,fun hn => (hn hh).elim⟩
  · exact (geom h).squareData F H hp hp' faith prod gen sphere h layer

end Diagram
end
end FourteenCovers.Coset

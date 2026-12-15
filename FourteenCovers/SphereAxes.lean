import FourteenCovers.SphereGeometry
import Mathlib.GroupTheory.SpecificGroups.Alternating
import FourteenCovers.AllLevels

/-!
## The icosahedral case and the link to the lifting theorem

Use the alternating group on five letters for the group of rotations.
The six axes give every surviving inertia vector, up to antipodes.
-/

namespace FourteenCovers.Square
open Module Equiv.Perm

abbrev Icosahedral := alternatingGroup (Fin 5)

theorem rotation_orders (x : Icosahedral) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5 := by
  have hs := mem_alternatingGroup.mp x.property
  rw [sign_of_cycleType] at hs
  have hb : x.val.cycleType.sum ≤ 5 := by
    rw [sum_cycleType]
    simpa using Finset.card_le_univ x.val.support
  have hm : ∀ n ∈ x.val.cycleType, 2 ≤ n := fun _ h => two_le_of_mem_cycleType h
  rw [← Subgroup.orderOf_coe x, ← lcm_cycleType]
  generalize x.val.cycleType = t at hs hb hm ⊢
  cases t using Multiset.induction_on with
  | empty => simp
  | cons m t =>
    have h₁ := hm m (by simp)
    cases t using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hb
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd hs (by decide)
    | cons n t =>
      have h₂ := hm n (by simp)
      cases t using Multiset.induction_on with
      | empty =>
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hb
        rcases (show m = 2 ∧ n = 2 ∨ m = 2 ∧ n = 3 ∨ m = 3 ∧ n = 2 by omega) with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | decide | exact absurd hs (by decide)
      | cons k t =>
        have h₃ := hm k (by simp)
        simp only [Multiset.sum_cons] at hb
        omega

def RotationImage.icosahedral {D : Type*} [Group D] (J : Subgroup Icosahedral)
    (π : J →* D) (onto : Function.Surjective π) : RotationImage Icosahedral D where
  size := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  period := rotation_orders
  J := J
  π := π
  onto := onto

open AllLevels Lifting

variable {A D K U W B R T G : Type*} {Y : Type} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] [MulAction D B] [Finite B]
  {q : RotationImage A D} {ρ : D →* Module.End K U} [CommRing T] [Algebra K T]
  {ax : Axes K T} {π : V T →ₗ[K] U}

/-- The two signs are automatic once the projected axes are among the
branch labels. Distinct branches can have the same label. -/
theorem Branches.vertex_images (a : Branches q ρ W B)
    (labels : ∀ i, π (ax.v i) ≠ 0 → ∃ w, a.label (a.orbit w) = π (ax.v i)) :
    VertexImages ax π (Nat.card B) := by
  classical
  letI := Fintype.ofFinite B
  refine ⟨Finset.univ.image a.label, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using
      (Finset.card_image_le (s := Finset.univ) (f := a.label))
  · intro i hi
    obtain ⟨w, hw⟩ := labels i hi
    exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hw⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (a.antipode w).trans (congrArg Neg.neg hw)⟩⟩

variable [Group G] [AddAction U Y] [MulAction D Y] [MulAction D R] [FiniteDimensional K U]
  [IsSimpleGroup A] [Finite A] [Finite D] [Finite K] [Finite W] [Nonempty W]
  {p g : ℕ} [CharP K p] {a : Branches q ρ W B}

/-- Assemble the exact input to `AllLevels.square_rigid` from the first
coefficient criterion, the axis labels and the two group actions. -/
noncomputable def Cover.squareData (C : Cover a Y R) (F : Filtration G T) (S : Subgroup G)
    (hp : Nat.card K = p) (hp' : 7 ≤ p) (faith : Function.Injective ρ) (e : Euler D U Y g)
    (layer : ∀ x ∈ F.P 1, x ∈ S ↔ π (F.coeff 1 x) = 0)
    (labels : ∀ i, π (ax.v i) ≠ 0 → ∃ w, a.label (a.orbit w) = π (ax.v i)) :
    SquareData F S ax π p (Nat.card B) (Nat.card D) g where
  layer := layer
  images := a.vertex_images labels
  geometry := fun _ => C.sphereData hp hp' faith e

end FourteenCovers.Square

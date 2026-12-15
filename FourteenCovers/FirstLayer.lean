import FourteenCovers.AxisTable
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace FourteenCovers.FirstLayer

open Lifting Module Finset
noncomputable section

variable {B : Type*} [CommRing B]

/-- Conjugation by T on the coordinates R, H, J. -/
def turn (x δ : B) (v : V B) : V B :=
  (δ*((x-1)*v.1 + (2*x-1)*v.2.2), δ*(v.1 + 2*v.2.1 - x*v.2.2),
    δ*(-x*v.1 + (x-1)*v.2.2))

theorem pentagon {x δ : B} (hx : x^2 = x+1) (hd : 2*δ = 1) :
    turn x δ (vectors x 1) = vectors x 2 ∧
    turn x δ (vectors x 2) = vectors x 3 ∧
    turn x δ (vectors x 3) = vectors x 4 ∧
    turn x δ (vectors x 4) = vectors x 5 ∧
    turn x δ (vectors x 5) = vectors x 1 := by
  have two : ∀ a b : B, δ*a = b ↔ a = 2*b := by
    intro a b
    constructor
    · rintro rfl; rw [← mul_assoc,hd,one_mul]
    · rintro rfl; rw [← mul_assoc,mul_comm δ,hd,one_mul]
  simp [vectors, turn, two]
  try ring_nf
  all_goals first | assumption | grind



variable {K : Type*} [Field K] [Algebra K B]

/-- Row reduction over the integers. Only the denominator two is needed. -/
theorem inverse (x : B) (a b c d e f : K) :
    let w : Axis → K := ![a+2*b+d+e, a+d+e, d+e-f, e-c, e+c, d+e+f]
    (∑ i, w i • vectors x i) =
      (2 : K) • ((algebraMap K B a + x * algebraMap K B d,
        algebraMap K B b + x * algebraMap K B e,
        algebraMap K B c + x * algebraMap K B f) : V B) := by
  dsimp only
  ext <;> simp [Axis, Fin.sum_univ_succ, vectors, Algebra.smul_def, map_ofNat] <;> ring

structure Frame (K B : Type*) [Field K] [CommRing B] [Algebra K B] where
  x : B
  golden : x^2 = x+1
  two : (2 : K) ≠ 0
  expand : ∀ y : B, ∃ a b : K, y = algebraMap K B a + x * algebraMap K B b
  rank : finrank K B = 2
  chart : V B ≃ₗ[B] V B

namespace Frame

variable (A : Frame K B)

def axis (i : Axis) := A.chart (vectors A.x i)

theorem coordinates (v : V B) :
    ∃ c : Axis → K, (∑ i, c i • A.axis i) = v := by
  obtain ⟨⟨r,h,j⟩,rfl⟩ := A.chart.surjective v
  obtain ⟨a,d,rfl⟩ := A.expand r
  obtain ⟨b,e,rfl⟩ := A.expand h
  obtain ⟨c,f,rfl⟩ := A.expand j
  let w : Axis → K := ![a+2*b+d+e, a+d+e, d+e-f, e-c, e+c, d+e+f]
  have z := inverse A.x a b c d e f
  refine ⟨fun i => (2 : K)⁻¹ * w i, ?_⟩
  let L : V B →ₗ[K] V B := A.chart.toLinearMap.restrictScalars K
  change (∑ i, ((2 : K)⁻¹ * w i) • L (vectors A.x i)) = L _
  simp_rw [← L.map_smul, ← map_sum, mul_smul, ← Finset.smul_sum]
  dsimp only at z
  unfold w
  rw [z,inv_smul_smul₀ A.two]

theorem spans : ⊤ ≤ Submodule.span K (Set.range A.axis) := by
  intro v _
  obtain ⟨c,rfl⟩ := A.coordinates v
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

variable [FiniteDimensional K B]

def basis : Basis Axis K (V B) :=
  basisOfTopLeSpanOfCardEqFinrank A.axis A.spans
    (by simp [V, Axis, finrank_prod,A.rank])

theorem basis_axis (i : Axis) : A.basis i = A.axis i := by
  simp [basis,coe_basisOfTopLeSpanOfCardEqFinrank]

theorem table : axisMatrix A.basis (2*A.x-1) = conference K :=
  axisMatrix_eq A.x A.golden A.chart.toLinearMap A.basis A.basis_axis

theorem nonscalar (a : K) : 2*A.x-1 ≠ algebraMap K B a := by
  intro eq
  have e := congrArg (fun M : Matrix Axis Axis K => M 0 1) A.table
  rw [eq] at e
  have h : conference K 0 1 = 1 := rfl
  change A.basis.repr ((algebraMap K B a) • A.basis 0) 1 = conference K 0 1 at e
  rw [IsScalarTower.algebraMap_smul B a, map_smul,h] at e
  simp at e

def axes : AllLevels.Axes K B :=
  ⟨A.basis, 2*A.x-1, conference K, A.nonscalar, conference_diag K,
    conference_off K, conference_sq K, .inr A.table⟩

end Frame

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] {G : Type*} [Group G]
  {F : Filtration G B} {A : Frame (ZMod p) B}

/-- One fifth power and the two conjugations on its leading coefficient.
The chart includes the unit converting H to the coefficient of T^5. -/
structure Seed (F : Filtration G B) (A : Frame (ZMod p) B) where
  δ : B
  half : 2*δ = 1
  pole : F.Hit ⊤ 1 (A.axis 0)
  flip : F.Hit ⊤ 1 (A.axis 0) → F.Hit ⊤ 1 (A.axis 1)
  rotate : ∀ v, F.Hit ⊤ 1 (A.chart v) → F.Hit ⊤ 1 (A.chart (turn A.x δ v))

namespace Seed

theorem hits (s : Seed F A) (i : Axis) : F.Hit ⊤ 1 (A.axis i) := by
  obtain ⟨e₂,e₃,e₄,e₅,_⟩ := pentagon A.golden s.half
  have h₁ := s.flip s.pole
  have h₂ := s.rotate _ h₁
  rw [e₂] at h₂
  have h₃ := s.rotate _ h₂
  rw [e₃] at h₃
  have h₄ := s.rotate _ h₃
  rw [e₄] at h₄
  have h₅ := s.rotate _ h₄
  rw [e₅] at h₅
  fin_cases i
  · exact s.pole
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

theorem full (s : Seed F A) (e₂ : 2 ≤ F.e) (v : V B) : F.Hit ⊤ 1 v := by
  have zero : F.Hit ⊤ 1 0 :=
    ⟨1,Subgroup.mem_top _,(F.P 1).one_mem,
      (F.ker le_rfl (by omega) (F.P 1).one_mem).mpr (F.P 2).one_mem⟩
  have scale (i : Axis) (c : ZMod p) : F.Hit ⊤ 1 (c • A.axis i) := by
    have mul (n : ℕ) : F.Hit ⊤ 1 (n • A.axis i) := by
      induction n with
      | zero => simpa using zero
      | succ n ih =>
        rw [succ_nsmul]
        exact F.hit_add ⊤ le_rfl (by omega) ih (s.hits i)
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact mul c.val
  obtain ⟨c,rfl⟩ := A.coordinates v
  suffices ∀ I : Finset Axis, F.Hit ⊤ 1 (∑ i ∈ I, c i • A.axis i) from this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert i J hi ih =>
    rw [sum_insert hi]
    exact F.hit_add ⊤ le_rfl (by omega) (scale i _) ih

end Seed
end
end FourteenCovers.FirstLayer

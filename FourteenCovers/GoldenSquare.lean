import FourteenCovers.ProjectiveImage
import Mathlib.Algebra.QuadraticAlgebra

/-!
A concrete model in every characteristic p > 5. Start with the algebra
B = F_p[x]/(x²−x−1), take the dual numbers over B and adjoin an eigenvalue
of the matrix of trace X = x+ε. The last quadratic extension serves only
to exhibit a pair of matrices without choosing a square root.
-/
namespace FourteenCovers.GoldenSquare
open FlagTable AxisMatrices
open scoped QuadraticAlgebra
variable (p : ℕ)

abbrev B := QuadraticAlgebra (ZMod p) 1 1
abbrev Dual := QuadraticAlgebra (B p) 0 0
def root : B p := ⟨0,1⟩
def trace : Dual p := ⟨root p,1⟩

abbrev Split := QuadraticAlgebra (Dual p) (-1) (trace p)
def x : Split p := ⟨⟨root p,0⟩,0⟩
def e : Split p := ⟨⟨0,1⟩,0⟩
def y : Split p := ⟨0,1⟩

theorem golden : x p ^ 2 = x p + 1 := by
  rw [pow_two]
  ext <;> simp [x,root]

theorem nilpotent : e p ^ 2 = 0 := by
  rw [pow_two]
  ext <;> simp [e]

theorem eigen : y p * (x p + e p - y p) = 1 := by
  ext <;> simp [x,e,y,trace,root]

def R : Mat (Split p) := !![0,1;-1,0]
def T : Mat (Split p) := !![y p,1;0,x p + e p - y p]

set_option maxHeartbeats 800000 in
def pair : Matrices (Split p) where
  R := R p
  T := T p
  x := x p
  e := e p
  golden := golden p
  square := nilpotent p
  detR := by simp [R,Matrix.det_fin_two]
  detT := by simpa [T,Matrix.det_fin_two] using eigen p
  trR := by simp [R,Matrix.trace_fin_two]
  trT := by simp [T,Matrix.trace_fin_two]
  trRT := by simp [R,T,Matrix.trace_fin_two]

set_option maxHeartbeats 800000 in
theorem separated : (pair p).Separated p := by
  intro a b c d h
  simp only [pair] at h
  have hr := congrArg (fun z : Split p => z.re.re) h
  have hi := congrArg (fun z : Split p => z.re.im) h
  have h₀ := congrArg (fun z : B p => z.re) hr
  have h₁ := congrArg (fun z : B p => z.im) hr
  have h₂ := congrArg (fun z : B p => z.re) hi
  have h₃ := congrArg (fun z : B p => z.im) hi
  simp [x,e,root] at h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

variable {p} [Fact p.Prime]

theorem kernel (hp : 5 < p) (w : Word) :
    perm p w = 1 ↔ (pair p).word w = 1 ∨ (pair p).word w = -1 :=
  (pair p).kernel hp (separated p) w

theorem scalar_iff (hp : 5 < p) (w : Word) :
    (∃ k : Split p, (pair p).word w = k • (1 : Mat (Split p))) ↔ perm p w = 1 :=
  (pair p).scalar_iff hp (separated p) w

/-- No choice of a residue root or a square root, and no splitting
assumption on p. The isomorphism preserves all generator words. -/
theorem realization (hp : 5 < p) :
    Voltage.Passport p ∧ Nat.card (pair p).image = 60 * p^6 ∧
    ∃ f : Voltage.monodromy p ≃* (pair p).image, ∀ w : Word,
      (f ⟨perm p w,perm_mem p w⟩).val = (pair p).project w :=
  ⟨Voltage.family hp, (pair p).image_card hp (separated p),
    (pair p).iso hp (separated p), (pair p).iso_word hp (separated p)⟩

end FourteenCovers.GoldenSquare

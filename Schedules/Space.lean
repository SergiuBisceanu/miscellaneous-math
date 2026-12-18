import Schedules.Base
noncomputable section
namespace Schedules
open Set
structure Shape (n : ℕ) (A : Type) where
  I : Fin n → Type
  finite : ∀ i, Fintype (I i)
  label : ((i : Fin n) → I i) → A

attribute [instance] Shape.finite

def Axis {J : Type} (e : J → ℝ × ℝ) : Prop :=
  (∀ a, 0 ≤ (e a).1 ∧ (e a).1 ≤ (e a).2 ∧ (e a).2 ≤ 1) ∧
  (∀ a b, a ≠ b → (e a).2 ≤ (e b).1 ∨ (e b).2 ≤ (e a).1) ∧
  ∀ t : unitInterval, ∃ a, (e a).1 < (e a).2 ∧ (t : ℝ) ∈ Icc (e a).1 (e a).2

variable {n : ℕ} {A X : Type}
abbrev Chart (S : Shape n A) :=
  {e : (i : Fin n) → S.I i → ℝ × ℝ // ∀ i, Axis (e i)}
abbrev Raw (n : ℕ) (A : Type) := Σ S : Shape n A, Chart S
abbrev Box (n : ℕ) := Fin n → ℝ × ℝ

def box (r : Raw n A) (j : ∀ i, r.1.I i) : Box n := fun i => r.2.val i (j i)
def Positive (b : Box n) : Prop := ∀ i, (b i).1 < (b i).2
def Inside (b : Box n) (x : Cube n) : Prop := ∀ i, (x i : ℝ) ∈ Icc (b i).1 (b i).2
def boxes (r : Raw n A) : Set (Box n × A) :=
  {p | ∃ j, Positive (box r j) ∧ (box r j, r.1.label j) = p}

def deletion (n : ℕ) (A : Type) : Setoid (Raw n A) := Setoid.ker boxes
abbrev Schedule (n : ℕ) (A : Type) := Quotient (deletion n A)
def q (r : Raw n A) : Schedule n A := Quotient.mk _ r

def parts (s : Schedule n A) : Set (Box n × A) :=
  Quotient.lift boxes (fun _ _ h => h) s

def Fits (U : A → Set X) (f : Cube n → X) (s : Schedule n A) : Prop :=
  ∀ b a, (b,a) ∈ parts s → ∀ x, Inside b x → f x ∈ U a

def RawFits (U : A → Set X) (f : Cube n → X) (r : Raw n A) : Prop :=
  ∀ j x, Inside (box r j) x → f x ∈ U (r.1.label j)

theorem continuous_q : Continuous (@q n A) := by
  letI : Setoid (Raw n A) := deletion n A
  exact continuous_quotient_mk'

theorem RawFits.fits {U : A → Set X} {f : Cube n → X} {r : Raw n A}
    (h : RawFits U f r) : Fits U f (q r) := by
  rintro b a ⟨j, _, he⟩
  cases he
  exact h j
end Schedules

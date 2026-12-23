import Mathlib

/-! Two first-return kernels with one private state each. Rows are indexed
by the current state. The private states are called x and y. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type}

/-- Shared transition matrix, private entrance columns, exit laws and loops. -/
structure Data (ι : Type) where
  T : ι → ι → ℝ
  c : ι → ℝ
  f : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  a : ℝ
  b : ℝ

/-- Block form of a matrix on the shared states and x,y in that order. -/
@[ext] structure Joint (ι : Type) where
  D : ι → ι → ℝ
  p : ι → ℝ
  q : ι → ℝ
  xO : ι → ℝ
  yO : ι → ℝ
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ

def Joint.Nonneg (M : Joint ι) : Prop :=
  (∀ i j, 0 ≤ M.D i j) ∧ (∀ i, 0 ≤ M.p i) ∧ (∀ i, 0 ≤ M.q i) ∧
  (∀ i, 0 ≤ M.xO i) ∧ (∀ i, 0 ≤ M.yO i) ∧
  0 ≤ M.xx ∧ 0 ≤ M.xy ∧ 0 ≤ M.yx ∧ 0 ≤ M.yy

def Joint.Positive (M : Joint ι) : Prop :=
  (∀ i j, 0 < M.D i j) ∧ (∀ i, 0 < M.p i) ∧ (∀ i, 0 < M.q i) ∧
  (∀ i, 0 < M.xO i) ∧ (∀ i, 0 < M.yO i) ∧
  0 < M.xx ∧ 0 < M.xy ∧ 0 < M.yx ∧ 0 < M.yy

def Joint.r (M : Joint ι) : ℝ := M.xy / (1 - M.xx)
def Joint.s (M : Joint ι) : ℝ := M.yx / (1 - M.yy)

/-- First-return equations after erasing y and after erasing x, respectively. -/
def Traces (d : Data ι) (M : Joint ι) : Prop :=
  (∀ i j, M.D i j + M.q i * (M.yO j / (1 - M.yy)) = d.T i j - d.c i * d.u j) ∧
  (∀ i, M.p i + M.q i * M.s = d.c i) ∧
  (∀ j, M.xO j + M.xy * (M.yO j / (1 - M.yy)) = (1 - d.a) * d.u j) ∧
  M.xx + M.xy * M.s = d.a ∧
  (∀ i j, M.D i j + M.p i * (M.xO j / (1 - M.xx)) = d.T i j - d.f i * d.v j) ∧
  (∀ i, M.q i + M.p i * M.r = d.f i) ∧
  (∀ j, M.yO j + M.yx * (M.xO j / (1 - M.xx)) = (1 - d.b) * d.v j) ∧
  M.yy + M.yx * M.r = d.b

def enterX (d : Data ι) (r s : ℝ) (i : ι) := (d.c i - s * d.f i) / (1 - r*s)
def enterY (d : Data ι) (r s : ℝ) (i : ι) := (d.f i - r * d.c i) / (1 - r*s)
def direct (d : Data ι) (r s : ℝ) (i j : ι) :=
  d.T i j - enterX d r s i * d.u j - enterY d r s i * d.v j

def Feasible (d : Data ι) (r s : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ r*s ≤ d.a ∧ r*s ≤ d.b ∧
  (∀ j, r * d.v j ≤ d.u j) ∧ (∀ j, s * d.u j ≤ d.v j) ∧
  (∀ i, r * d.c i ≤ d.f i) ∧ (∀ i, s * d.f i ≤ d.c i) ∧
  (∀ i j, 0 ≤ direct d r s i j)

def candidate (d : Data ι) (r s : ℝ) : Joint ι where
  D := direct d r s
  p := enterX d r s
  q := enterY d r s
  xO := fun j => ((1 - d.a) / (1 - r*s)) * (d.u j - r * d.v j)
  yO := fun j => ((1 - d.b) / (1 - r*s)) * (d.v j - s * d.u j)
  xx := 1 - (1 - d.a) / (1 - r*s)
  xy := ((1 - d.a) / (1 - r*s)) * r
  yx := ((1 - d.b) / (1 - r*s)) * s
  yy := 1 - (1 - d.b) / (1 - r*s)

def family (h : ℝ) : Data (Fin 2) where
  T := fun i j => if i = j then 17/24 else 7/24
  c := ![2/3, 1/3]
  f := ![1/3, 2/3]
  u := ![2/3, 1/3]
  v := ![1/3, 2/3]
  a := h
  b := h

end MarkovTraces

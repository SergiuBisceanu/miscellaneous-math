import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The vertical-axis example

All coordinates, rotations, tensor entries and polynomial coefficients
are explicit. Square roots of positive integers are taken in ℝ and then
included in ℂ. The form on tensors is bilinear.
-/

namespace TwoIcosahedra.Example

open Polynomial Complex

noncomputable section

def r : ℂ := ↑(Real.sqrt 5)
def φ : ℂ := (1 + r) / 2
def a : ℂ := (3 - r) / 2
def b : ℂ := (3 + r) / 2

lemma r_sq : r ^ 2 = 5 := by
  unfold r
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma r_ne : r ≠ 0 := by
  intro h
  have := r_sq
  norm_num [h] at this

theorem golden : φ ^ 2 = b ∧ a * b = 1 ∧ a + b = 3 ∧ b - a = r := by
  unfold φ a b
  refine ⟨?_, ?_, by ring, by ring⟩
  · linear_combination r_sq / 4
  · linear_combination -r_sq / 4

def cubic (t x y z : ℂ) : ℂ := z * (z ^ 2 - a * x ^ 2 - b * y ^ 2 + r * t * x * y)

/-- One equation for each of the three cyclic placements of the zero.
Taking ε = 1 and ε = -1 gives all six axes. -/
theorem axes (t ε : ℂ) (hε : ε ^ 2 = 1) :
    cubic t 0 ε φ = 0 ∧ cubic t ε φ 0 = 0 ∧ cubic t φ 0 ε = 0 := by
  simp [cubic, hε, golden.1, golden.2.1]

/-- Pulling the cubic back through the rotation changes t to -t. -/
theorem pullback {c s t : ℂ} (h : c ^ 2 + s ^ 2 = 1) (ht : c * t = s) (x y z : ℂ) :
    cubic t (c*x - s*y) (s*x + c*y) z = cubic (-t) x y z := by
  unfold cubic a b
  linear_combination
    -z * ((3-r)/2 * x^2 + (3+r)/2 * y^2 + r*t*x*y) * h +
    z * r * (s*(x^2-y^2) + 2*c*x*y) * ht

theorem moved_axes {c s t : ℂ} (h : c ^ 2 + s ^ 2 = 1) (ht : c * t = s)
    (ε : ℂ) (hε : ε ^ 2 = 1) :
    cubic t (-s*ε) (c*ε) φ = 0 ∧
    cubic t (c*ε - s*φ) (s*ε + c*φ) 0 = 0 ∧
    cubic t (c*φ) (s*φ) ε = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := axes (-t) ε hε
  rw [← pullback h ht] at h₁ h₂ h₃
  simpa using And.intro h₁ (And.intro h₂ h₃)

/-- The three slices of the symmetric tensor. -/
def tensor (t : ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  let u := -a / 3
  let v := -b / 3
  let w := r * t / 6
  ![![![0,0,u], ![0,0,w], ![u,w,0]],
    ![![0,0,w], ![0,0,v], ![w,v,0]],
    ![![u,w,0], ![w,v,0], ![0,0,1]]]

theorem tensor_symmetric (t : ℂ) (i j k : Fin 3) :
    tensor t i j k = tensor t j i k ∧ tensor t i j k = tensor t i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> exact ⟨rfl, rfl⟩

theorem tensor_cubic (t x y z : ℂ) :
    (∑ i, ∑ j, ∑ k, tensor t i j k * ![x,y,z] i * ![x,y,z] j * ![x,y,z] k) =
    cubic t x y z := by
  simp [tensor, cubic, Fin.sum_univ_succ]
  ring

theorem tensor_trace (t : ℂ) (k : Fin 3) : (∑ i, tensor t i i k) = 0 := by
  fin_cases k <;> simp [tensor, a, b, Fin.sum_univ_succ]
  ring

def normSq (t : ℂ) := ∑ i, ∑ j, ∑ k, (tensor t i j k) ^ 2

theorem tensor_norm (t : ℂ) : normSq t = 5 / 6 * (4 + t ^ 2) := by
  simp [normSq, tensor, a, b, Fin.sum_univ_succ]
  linear_combination (1+t^2)/6 * r_sq

def c : ℂ := I / ↑(Real.sqrt 3)
def s : ℂ := -2 / ↑(Real.sqrt 3)
def t₀ : ℂ := 2 * I

theorem null_rotation : c ^ 2 + s ^ 2 = 1 ∧ c ≠ 0 ∧ c * t₀ = s ∧ normSq t₀ = 0 := by
  have hd : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : (↑(Real.sqrt 3) : ℂ) ≠ 0 := by
    intro he
    norm_num [he] at hd
  unfold c s t₀
  refine ⟨?_, div_ne_zero I_ne_zero hn, ?_, ?_⟩
  · rw [div_pow, div_pow, I_sq, hd]
    norm_num
  · rw [div_mul_eq_mul_div, mul_left_comm, ← sq, I_sq]
    ring
  · rw [tensor_norm, mul_pow, I_sq]
    norm_num

/-- Specialise both sets of vanishing identities to the null example. -/
theorem common_axes (ε : ℂ) (hε : ε ^ 2 = 1) :
    cubic t₀ 0 ε φ = 0 ∧ cubic t₀ ε φ 0 = 0 ∧ cubic t₀ φ 0 ε = 0 ∧
    cubic t₀ (-s*ε) (c*ε) φ = 0 ∧ cubic t₀ (c*ε - s*φ) (s*ε + c*φ) 0 = 0 ∧
    cubic t₀ (c*φ) (s*φ) ε = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := axes t₀ ε hε
  exact ⟨h₁, h₂, h₃, moved_axes null_rotation.1 null_rotation.2.2.1 ε hε⟩

/-- No complex multiple of two real coordinates can give this pair. -/
def NonrealPair (x y : ℂ) : Prop :=
  ¬ ∃ (w : ℂ) (u v : ℝ), x = w * u ∧ y = w * v

open scoped ComplexConjugate in
private theorem nonreal {x y : ℂ} (hx : conj x = x) (hy : conj y = y)
    (hxy : x ^ 2 + y ^ 2 ≠ 0) : NonrealPair (c*x - s*y) (s*x + c*y) := by
  have hc : conj c = -c := by simp [c, neg_div]
  have hs : conj s = s := by
    simp only [s, map_div₀, map_neg, show (2 : ℂ) = 1 + 1 by norm_num, map_add,
      map_one, Complex.conj_ofReal]
  have hs' : s ≠ 0 := by
    rw [← null_rotation.2.2.1]
    exact mul_ne_zero null_rotation.2.1 (by simp [t₀])
  have he : (c*x - s*y) * conj (s*x + c*y) - (s*x + c*y) * conj (c*x - s*y) =
      2 * c * s * (x^2 + y^2) := by
    simp only [map_add, map_sub, map_mul, hx, hy, hc, hs]
    ring
  rintro ⟨w, u, v, hu, hv⟩
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    null_rotation.2.1) hs') hxy
  rw [← he, hu, hv, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

/-- After rotation none of the six projective axes has a real representative.
Both signs ε are covered. -/
theorem disjoint_axes (ε : ℝ) (hε : ε ^ 2 = 1) :
    NonrealPair (-s*ε) (c*ε) ∧ NonrealPair (c*ε - s*φ) (s*ε + c*φ) ∧
    NonrealPair (c*φ) (s*φ) := by
  let p := (1 + Real.sqrt 5) / 2
  have hp : 0 < p := by unfold p; positivity
  have he : φ = (p : ℂ) := by simp [φ, r, p]
  rw [he]
  have h (x y : ℝ) (hn : 0 < x ^ 2 + y ^ 2) :
      NonrealPair (c*x - s*y) (s*x + c*y) := by
    apply nonreal (Complex.conj_ofReal x) (Complex.conj_ofReal y)
    exact_mod_cast hn.ne'
  simpa using And.intro (h 0 ε (by simp [hε]))
    (And.intro (h ε p (by positivity)) (h p 0 (by positivity)))

/-- Homogeneous binary sextic in coordinates [u:v] with z = v/u. -/
def binary (u v : ℂ) : ℂ :=
  cubic t₀ (u^2-v^2) (I*(u^2+v^2)) (2*u*v)

theorem binary_formula (u v : ℂ) :
    binary u v = 2*u*v*(-r*u^4 + 10*u^2*v^2 + 3*r*v^4) := by
  unfold binary cubic t₀ a b
  linear_combination
    2*u*v*(-(3+r)/2*(u^2+v^2)^2 + 2*r*(u^2-v^2)*(u^2+v^2)) * I_sq

def affine : ℂ[X] := C (-2*r) * X + 20 * X ^ 3 + C (6*r) * X ^ 5

def reciprocal : ℂ[X] := (C (6*r) + 20 * X ^ 2 - C (2*r) * X ^ 4) * X

theorem charts (z : ℂ) : affine.eval z = binary 1 z ∧ reciprocal.eval z = binary z 1 := by
  simp [affine, reciprocal, binary_formula]
  constructor <;> ring

/-- A Bézout identity for the affine polynomial and its derivative. -/
theorem affine_separable : affine.Separable := by
  refine ⟨C (-135*r/64) * X^3 - C (285/64) * X,
    C (27*r/64) * X^4 + C (93/64) * X^2 - C (r/10), ?_⟩
  apply Polynomial.funext
  intro z
  simp [affine, derivative_mul]
  linear_combination (3*z^4/8 + 1/5) * r_sq

theorem six_simple_roots :
    affine.roots.Nodup ∧ affine.roots.toFinset.card = 5 ∧ rootMultiplicity 0 reciprocal = 1 := by
  have hdeg : affine.natDegree = 5 := by
    unfold affine
    compute_degree
    all_goals simp [r_ne]
  have hnodup := nodup_roots affine_separable
  have he := natDegree_eq_card_roots (IsAlgClosed.splits affine)
  rw [Polynomial.map_id] at he
  refine ⟨hnodup, by rw [Multiset.toFinset_card_of_nodup hnodup, ← he, hdeg], ?_⟩
  let q : ℂ[X] := C (6*r) + 20 * X ^ 2 - C (2*r) * X ^ 4
  have hq : ¬ q.IsRoot 0 := by simp [q, IsRoot.def, r_ne]
  have hn : q ≠ 0 := by rintro h; exact hq (by simp [h])
  simpa only [map_zero, sub_zero, pow_one, rootMultiplicity_eq_zero hq, zero_add]
    using rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 1) hn

end

end TwoIcosahedra.Example

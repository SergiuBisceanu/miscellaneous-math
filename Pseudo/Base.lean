import Mathlib

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

def q (t : ℝ) : ℝ := 2 - 2 * cos t
def K (r t : ℝ) : ℝ := sin t / (1 - 2 * r * cos t + r ^ 2)
def weight (r : ℝ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, r ^ u
/-- The extension only needs the monotone weight to tend to one at the right end. -/
structure Admissible (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  mono : MonotoneOn w (Ioo 0 1)
  bounds : ∀ {r}, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ w r ∧ w r ≤ 1
  limit : Tendsto w (𝓝[<] 1) (𝓝 1)

def S (w : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in Ioo (0 : ℝ) 1, w r * K r t
def h (w : ℝ → ℝ) (t : ℝ) : ℝ := t ^ 2 / q t * S w t
def wave (x t : ℝ) : ℝ := (x * sin t - sin (x * t)) / q t
def H (w : ℝ → ℝ) (x : ℝ) : ℝ := 2 / π * ∫ t in Ioo 0 π, wave x t * S w t
def basis (m : ℕ) (x : ℝ) : ℝ := x * ∏ j ∈ Finset.range m, (x ^ 2 - ((j : ℝ) + 1) ^ 2)
def waveTerm (m : ℕ) (x t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * basis (m+1) x / ((2*m+3).factorial : ℝ) * (sin t * q t ^ m)
end Pseudo

import Pseudo

/-!
Check the statements against a separate transcription of the paper. These tests
use the original exponents, the square nodes and the moment index starting at 1.
No convergence, interpolation or regularity hypotheses are supplied for Lambda.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace PseudogammaStatements

-- Transcribe equation (18) independently with its original index conventions.
-- At n = 0 the inner product is empty.
def A (n : ℕ) (x : ℝ) :=
  ∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^
    (((-1 : ℝ)^(n+k) / (((n-k).factorial : ℝ) * ((k+n-1).factorial : ℝ))) *
      ((2*(k : ℝ)-1) / (2*(n : ℝ)-1)) *
        (x * ∏ j ∈ Finset.range (n-1), (x^2 - ((j : ℝ)+1)^2)))

def f (x : ℝ) := log (∏' n : ℕ, A n x)

theorem product (x : ℝ) : HasProd (fun n => A n x) (Pseudo.Lambda x) :=
  Pseudo.ulgenes_product x

theorem agree : f = Pseudo.L := by
  funext x
  exact congrArg Real.log (product x).tprod_eq

example : (StrictConvexOn ℝ (Ioi 0) f ∧ StrictConcaveOn ℝ (Iio 0) f) ∧
    (∀ x : ℝ, x ≠ 0 → 0 < x * deriv (deriv f) x ∧ x * deriv (deriv f) x < 2) ∧
    Tendsto (fun x => x * deriv (deriv f) x) (cocompact ℝ) (𝓝 1) := by
  rw [agree]
  exact ⟨Pseudo.figure_three, fun _ hx => Pseudo.curvature hx, Pseudo.curvature_limit⟩

example (x : ℝ) : Tendsto (fun n : ℕ => x *
    (Lagrange.interpolate (Finset.range n) (fun j => ((j : ℝ)+1)^2)
      (fun j => log ((j+1).factorial : ℝ) / ((j : ℝ)+1))).eval (x^2))
    atTop (𝓝 (f x)) := by
  rw [agree]
  have h := Pseudo.newton_convergence x
  simp_rw [Pseudo.square_interpolation] at h
  exact h

example (w : ℝ → ℝ) (u : ℕ → ℝ) (h0 : u 0 = 0)
    (hw : MonotoneOn w (Ioo 0 1)) (hb : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ w r ∧ w r ≤ 1)
    (hl : Tendsto w (𝓝[<] 1) (𝓝 1))
    (hm : ∀ n : ℕ, 1 ≤ n → u (n+1) - 2*u n + u (n-1) =
      ∫ r in Ioo (0 : ℝ) 1, r^(n-1) * w r) : Pseudo.Conclusion u w := by
  apply Pseudo.moment_criterion_on hw hb hl h0
  intro n
  have he := hm (n+1) (by omega)
  simp only [Nat.add_sub_cancel, mul_comm _ (w _)] at he
  rw [← he]
  ring

example {β : ℝ} (hb : 1 ≤ β) :
    Pseudo.Conclusion (fun n => log (Gamma ((n : ℝ) + β) / Gamma β))
      (fun r => r ^ (β - 1) * ∫ u in Ioo (0 : ℝ) 1, r ^ u) :=
  Pseudo.shifted_gamma hb

end PseudogammaStatements

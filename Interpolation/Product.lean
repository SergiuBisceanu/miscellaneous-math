import Interpolation.Fibres

/-!
The product law on principal units follows from the power limit for the
logarithm and convergence of iterated pth powers to one.
-/

namespace Interpolation.Product

open Filter Topology

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {p : ℕ}

/-- The extra factor in the difference quotient of a product tends to one. -/
theorem additive_of_limit (hp : p.Prime) (hsmall : ‖(p : K)‖ < 1)
    (hlim : ∀ z : K, ‖z - 1‖ < 1 →
      Tendsto (fun n : ℕ => (z ^ (p ^ n) - 1) / (p : K) ^ n) atTop (𝓝 (Fibres.logSeries z))) :
    Kernel.AdditiveOnUnits (Fibres.logSeries (K := K)) := by
  intro a b ha hb
  have h := ((hlim a ha).mul (Kernel.powers_tendsto hp hsmall hb)).add (hlim b hb)
  rw [mul_one] at h
  refine tendsto_nhds_unique (hlim _ (Kernel.mul_mem ha hb)) (h.congr ?_)
  intro n
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [mul_pow]
  field_simp
  ring

end Interpolation.Product

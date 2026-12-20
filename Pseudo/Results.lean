import Pseudo.Coeff
import Pseudo.Newton
import Pseudo.Interpolate
import Pseudo.Weight
import Pseudo.Family
import Pseudo.Shift

/-!
Theorems about Ulgenes's actual product. The quotient of gamma functions
in each exponent is the polynomial basis, so that values at its removable
singularities are included. Both indices in the product start at zero here.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

theorem Admissible.shape {w : ℝ → ℝ} (a : Admissible w) : Shape w :=
  ⟨a.S_bound, a.h_anti, a.h_zero, a.h_pi, a.S_smooth⟩

theorem shape : Shape weight := weight_ok.shape

/-- The extension from factorials to arbitrary increasing moment weights. -/
theorem moment_criterion {w : ℝ → ℝ} (a : Admissible w) {u : ℕ → ℝ} (h0 : u 0 = 0)
    (hu : Moments u w) : Conclusion u w :=
  a.shape.criterion a h0 hu

/-- Only the values of the weight on the open unit interval matter. -/
theorem moment_criterion_on {w : ℝ → ℝ} (hm : MonotoneOn w (Ioo 0 1))
    (hb : ∀ {r}, r ∈ Ioo (0 : ℝ) 1 → 0 ≤ w r ∧ w r ≤ 1)
    (hl : Tendsto w (𝓝[<] 1) (𝓝 1)) {u : ℕ → ℝ} (h0 : u 0 = 0)
    (hu : Moments u w) : Conclusion u w := by
  have lower : BddBelow (w '' Ioo 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hb hr).1
  have upper : BddAbove (w '' Ioo 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hb hr).2
  obtain ⟨v, hv, he⟩ := hm.exists_monotone_extension lower upper
  have a : Admissible v := by
    refine ⟨hv.measurable, hv.monotoneOn _, ?_, hl.congr' ?_⟩
    · intro r hr
      rw [← he hr]
      exact hb hr
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact he hr
  have hmom : Moments u v := by
    intro n
    rw [hu n]
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [he hr])
  have hs : S w = S v := by
    funext t
    exact setIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [he hr])
  have heq : limitFn u w = limitFn u v := by
    funext x
    rw [limitFn, limitFn, H, H, hs]
  unfold Conclusion
  rw [heq]
  exact moment_criterion a h0 hmom

/-- The odd data log(Γ(n+β)/Γ(β)), for every real β ≥ 1. -/
theorem shifted_gamma {β : ℝ} (hb : 1 ≤ β) :
    Conclusion (gammaData β) (shifted β) :=
  moment_criterion (shifted_ok hb weight_ok) (gammaData_zero hb) (gammaData_second hb)


/-- The factor indexed by n=m+1 in equation (18), multiplying over 1 ≤ k+1 ≤ n. -/
def factor (m : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range (m+1), ((k : ℝ) + 1) ^
    (((-1 : ℝ) ^ (m-k) * (2*(k : ℝ)+1) * basis m x) /
      (((m-k).factorial : ℝ) * ((m+k+1).factorial : ℝ) * (2*(m : ℝ)+1)))

def Lambda (x : ℝ) : ℝ := ∏' m, factor m x
def L (x : ℝ) : ℝ := log (Lambda x)
def c (m : ℕ) := ulgenes (m+1)
def Q (n : ℕ) := newton c n

/-- The basis is the gamma quotient wherever its denominator is regular.
The polynomial specifies the continuation at every remaining real point. -/
theorem gamma_ratio (m : ℕ) {x : ℝ} (hx : Gamma (x - m) ≠ 0) :
    Gamma (x + (m : ℝ) + 1) / Gamma (x - m) = basis m x := by
  apply (div_eq_iff hx).2
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hx
    have h : x ≠ 0 := fun h => hx (by rw [h, Real.Gamma_zero])
    simp [basis, Real.Gamma_add_one h]
  | succ m ih =>
    rw [Nat.cast_succ] at hx ⊢
    have h₁ : x - ((m : ℝ) + 1) ≠ 0 := fun h => hx (by rw [h, Real.Gamma_zero])
    have h₂ : x + ((m : ℝ) + 1) ≠ 0 := by
      intro h
      apply hx
      rw [show x - ((m : ℝ) + 1) = -(((2*(m+1) : ℕ) : ℝ)) by push_cast; linarith,
        Real.Gamma_neg_nat_eq_zero]
    have h₃ : Gamma (x - m) = (x - ((m : ℝ)+1)) * Gamma (x - ((m : ℝ)+1)) := by
      convert Real.Gamma_add_one h₁ using 2
      ring
    have hn : Gamma (x - m) ≠ 0 := by rw [h₃]; exact mul_ne_zero h₁ hx
    rw [Real.Gamma_add_one h₂, ← add_assoc, ih hn, h₃]
    simp only [basis, Finset.prod_range_succ]
    ring

theorem factor_eq (m : ℕ) (x : ℝ) :
    factor m x = exp (c m * basis m x) := by
  unfold c ulgenes
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [Real.rpow_def_of_pos (by positivity), Nat.add_sub_add_right,
    show m+1+k = m+k+1 by omega, Nat.cast_succ, show 2*((m : ℝ)+1)-1 = 2*m+1 by ring]
  congr 1
  field_simp

theorem integral_coeff_eq : coeff weight = c :=
  funext (coeff_eq (coeff weight) (shape.newton_nat weight_ok))

theorem series_eq (x : ℝ) : HasSum (fun m => c m * basis m x) (H weight x) := by
  rw [← integral_coeff_eq]
  exact shape.newton_sum x

theorem product_eq (x : ℝ) : HasProd (fun m => factor m x) (exp (H weight x)) := by
  simp_rw [factor_eq, Real.exp_eq_exp_ℝ]
  exact (series_eq x).exp

theorem Lambda_eq (x : ℝ) : Lambda x = exp (H weight x) := (product_eq x).tprod_eq

/-- Equation (18) with Ulgenes's original indices. The zeroth product is empty.
The quotient of Gamma functions is continued as in footnote 5. -/
def originalFactor (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^
    (((-1 : ℝ)^(n+k) / (((n-k).factorial : ℝ) * ((k+n-1).factorial : ℝ))) *
      ((2*(k : ℝ)-1) / (2*(n : ℝ)-1)) * basis (n-1) x)

theorem reindex_factor (m : ℕ) (x : ℝ) : factor m x = originalFactor (m+1) x := by
  apply Finset.prod_bij (fun k _ => k+1)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ e
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hs : (-1 : ℝ)^(m+1+(k+1)) = (-1 : ℝ)^(m-k) := by
      rw [show m+1+(k+1) = m-k+2*(k+1) by omega, pow_add, pow_mul]
      norm_num
    rw [hs, Nat.add_sub_add_right, show k+1+(m+1)-1 = m+k+1 by omega,
      Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_succ]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem ulgenes_product (x : ℝ) : HasProd (fun n => originalFactor n x) (Lambda x) := by
  have h : ∀ n : ℕ, n ∉ Set.range Nat.succ → originalFactor n x = 1 := by
    rintro (_ | n) hn
    · simp [originalFactor]
    · exact (hn ⟨n, rfl⟩).elim
  apply (Nat.succ_injective.hasProd_iff (f := fun n => originalFactor n x) h).mp
  rw [Lambda_eq]
  simpa only [Function.comp_def, reindex_factor] using product_eq x

theorem Lambda_pos (x : ℝ) : 0 < Lambda x := by rw [Lambda_eq]; exact exp_pos _

theorem L_eq : L = H weight := by
  funext x
  rw [L, Lambda_eq, Real.log_exp]

theorem Lambda_nat (n : ℕ) : Lambda n = (n.factorial : ℝ) := by
  rw [Lambda_eq, shape.H_nat weight_ok, Real.exp_log (by positivity)]

theorem Lambda_neg (x : ℝ) : Lambda (-x) = (Lambda x)⁻¹ := by
  have he : H weight (-x) = -H weight x := by
    refine (series_eq (-x)).unique ((series_eq x).neg.congr_fun ?_)
    intro m
    simp [basis]
  rw [Lambda_eq, Lambda_eq, he, Real.exp_neg]

theorem Lambda_neg_nat (n : ℕ) : Lambda (-(n : ℝ)) = (n.factorial : ℝ)⁻¹ := by
  rw [Lambda_neg, Lambda_nat]

theorem newton_data (n : ℕ) : partialSum c n n = log (n.factorial : ℝ) := by
  rw [← integral_coeff_eq]
  exact shape.newton_nat weight_ok n

/-- The square nodes give the unique polynomial of degree less than n. -/
theorem square_interpolation (n : ℕ) :
    Q n = Lagrange.interpolate (Finset.range n) node value :=
  eq_interpolant c newton_data n

theorem polynomial_nodes (n j : ℕ) (hj : j ≤ n) :
    (j : ℝ) * (Q n).eval ((j : ℝ)^2) = log (j.factorial : ℝ) ∧
    (-(j : ℝ)) * (Q n).eval ((-(j : ℝ))^2) = -log (j.factorial : ℝ) := by
  unfold Q
  rw [newton_eval, newton_eval, partial_neg, partial_stable c j n hj, newton_data]
  exact ⟨rfl,rfl⟩

theorem newton_convergence (x : ℝ) :
    Tendsto (fun n => x * (Q n).eval (x^2)) atTop (𝓝 (L x)) := by
  simp_rw [Q, newton_eval, L_eq]
  exact (series_eq x).tendsto_sum_nat

theorem finite_product (n : ℕ) (x : ℝ) :
    (∏ m ∈ Finset.range n, factor m x) = exp (x * (Q n).eval (x^2)) := by
  simp_rw [factor_eq, Q, newton_eval, partialSum, Real.exp_sum]

/-- The probability density in the final integral of the paper. -/
def p (t : ℝ) : ℝ := 2 / π * density weight t

theorem probability_density :
    ContinuousOn p (Ioo 0 π) ∧ (∀ t ∈ Ioo 0 π, 0 ≤ p t) ∧
      IntegrableOn p (Ioo 0 π) ∧ (∫ t in Ioo 0 π, p t) = 1 := by
  refine ⟨continuousOn_const.mul
    (shape.hc.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).neg,
    fun _ ht => mul_nonneg (by positivity) (shape.density_pos ht),
    shape.density_int.const_mul _, ?_⟩
  unfold p
  rw [integral_const_mul, shape.mass]
  field_simp

/-- Both derivatives exist at every point, including zero. -/
theorem derivatives (x : ℝ) :
    HasDerivAt L (H₁ weight x) x ∧ HasDerivAt (deriv L) (H₂ weight x) x := by
  rw [L_eq]
  refine ⟨shape.deriv_H x, ?_⟩
  rw [show deriv (H weight) = H₁ weight from funext fun y => (shape.deriv_H y).deriv]
  exact shape.deriv_H₁ x

theorem curvature_integral (x : ℝ) :
    x * deriv (deriv L) x = ∫ t in Ioo 0 π, (1 - cos (x*t)) * p t := by
  rw [(derivatives x).2.deriv, shape.cos_formula]
  have he (t : ℝ) : (1 - cos (x*t)) * p t =
      2 / π * (density weight t - cos (x*t) * density weight t) := by
    unfold p
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub shape.density_int (shape.cos_int x), shape.mass]
  rfl

theorem curvature {x : ℝ} (hx : x ≠ 0) :
    0 < x * deriv (deriv L) x ∧ x * deriv (deriv L) x < 2 := by
  rw [L_eq]
  exact shape.curvature hx

theorem curvature_limit :
    Tendsto (fun x => x * deriv (deriv L) x) (cocompact ℝ) (𝓝 1) := by
  rw [L_eq]
  exact shape.curvature_limit

/-- The two assertions from the caption to Figure 3, with strict inequalities. -/
theorem figure_three :
    StrictConvexOn ℝ (Ioi 0) (fun x => log (Lambda x)) ∧
    StrictConcaveOn ℝ (Iio 0) (fun x => log (Lambda x)) := by
  change StrictConvexOn ℝ (Ioi 0) L ∧ StrictConcaveOn ℝ (Iio 0) L
  rw [L_eq]
  exact ⟨shape.convex, shape.concave⟩

end Pseudo

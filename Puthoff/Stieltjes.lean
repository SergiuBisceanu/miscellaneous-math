import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For finite measures supported on the nonnegative axis, equality of all
real Stieltjes readings determines the measure. A divided difference gives
the moments of y = 1/(1+x), without differentiation or moment assumptions.
-/

noncomputable section
namespace Puthoff.Stieltjes
open Filter Topology Set MeasureTheory BoundedContinuousFunction

/-- A bounded continuous extension of 1/(1+x) that separates all real points. -/
private def y : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x => 1 - x/(1+|x|)) (by fun_prop (disch := intro x; positivity)) 2 (by
    intro x
    rw [Real.norm_eq_abs]
    have h : |x/(1+|x|)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1+|x|), div_le_iff₀ (by positivity)]
      linarith
    have := abs_le.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma y_eq {x : ℝ} (hx : 0 ≤ x) : y x = 1/(1+x) := by
  change 1 - x/(1+|x|) = _
  rw [abs_of_nonneg hx]
  field_simp
  ring

private lemma y_inj : Function.Injective y := by
  intro x z hx
  change 1-x/(1+|x|) = 1-z/(1+|z|) at hx
  have he := sub_right_inj.mp hx
  field_simp at he
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hx, abs_of_nonneg hz] at he
    linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hz] at he
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hz] at he
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hz] at he
    linarith

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private def F (μ : Measure ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  ∫ x, y x^n/(1+e*x) ∂μ

private lemma majorant (n : ℕ) {e x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) :
    ‖y x^n/(1+e*x)‖ ≤ 1 := by
  rw [y_eq hx, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h : 1/(1+x) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (pow_le_one₀ (by positivity) h).trans (by nlinarith)

private lemma kernel_int (hp : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Integrable (fun x => y x^n/(1+e*x)) μ := by
  have hy : Measurable y := y.continuous.measurable
  refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hp] with x hx
  exact majorant n he hx

private lemma right_limit (hp : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Tendsto (F μ n) (𝓝[>] e) (𝓝 (F μ n e)) := by
  unfold F
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (kernel_int hp n (he.trans (le_of_lt ht))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hp] with x hx
    exact majorant n (he.trans (le_of_lt ht)) hx
  · exact integrable_const _
  · filter_upwards [hp] with x hx
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun t => y x^n/(1+t*x)) e by fun_prop (disch := positivity)).tendsto

omit [IsFiniteMeasure μ] in
private lemma first (hp : ∀ᵐ x ∂μ, 0 ≤ x) {e : ℝ} (he : 0 < e) :
    F μ 0 e = e⁻¹*(∫ x, 1/(e⁻¹+x) ∂μ) := by
  unfold F
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [pow_zero]
  have h : 0 < e⁻¹+x := by positivity
  field_simp

private lemma step (hp : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (e-1)*F μ (n+1) e = e*F μ n e-F μ n 1 := by
  unfold F
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((kernel_int hp n he).const_mul _) (kernel_int hp n (by norm_num))]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [pow_succ, one_mul]
  conv_lhs => rhs; lhs; rhs; rw [y_eq hx]
  field_simp
  ring

private lemma all_equal (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hq : ∀ᵐ x ∂ν, 0 ≤ x)
    (hg : ∀ s : ℝ, 0 < s → (∫ x, 1/(s+x) ∂μ) = ∫ x, 1/(s+x) ∂ν) :
    ∀ n : ℕ, ∀ e : ℝ, 0 ≤ e → F μ n e = F ν n e := by
  have hlim : ∀ n : ℕ, ∀ e : ℝ, 0 ≤ e →
      (∀ t, e < t → F μ n t = F ν n t) → F μ n e = F ν n e := by
    intro n e he hh
    refine tendsto_nhds_unique ((right_limit hp n he).congr' ?_) (right_limit hq n he)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hh x hx
  intro n
  induction n with
  | zero =>
    intro e he
    apply hlim 0 e he
    intro t ht
    have ht' := he.trans_lt ht
    rw [first hp ht', first hq ht', hg _ (inv_pos.mpr ht')]
  | succ n ih =>
    have reg : ∀ e : ℝ, 0 ≤ e → e ≠ 1 → F μ (n+1) e = F ν (n+1) e := by
      intro e he hne
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      rw [step hp n he, step hq n he, ih _ he, ih _ zero_le_one]
    intro e he
    by_cases h : e = 1
    · subst e
      exact hlim _ _ he (fun t ht => reg t (he.trans ht.le) ht.ne')
    exact reg e he h

/-- All moments after the bounded change of variable y = 1/(1+x). -/
theorem moments (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hq : ∀ᵐ x ∂ν, 0 ≤ x)
    (hg : ∀ s : ℝ, 0 < s → (∫ x, 1/(s+x) ∂μ) = ∫ x, 1/(s+x) ∂ν)
    (n : ℕ) : (∫ x, (1/(1+x))^n ∂μ) = ∫ x, (1/(1+x))^n ∂ν := by
  have eq {τ : Measure ℝ} (h : ∀ᵐ x ∂τ, 0 ≤ x) :
      F τ n 0 = ∫ x, (1/(1+x))^n ∂τ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [y_eq hx]
  rw [← eq hp, ← eq hq, all_equal hp hq hg n _ le_rfl]


/-- Polynomial functions of y form a point-separating algebra. -/
private def algebra : StarSubalgebra ℝ (ℝ →ᵇ ℝ) where
  carrier := {f | ∃ p : Polynomial ℝ, ∀ x, f x = p.eval (y x)}
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q, fun x => by simp [hp, hq]⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, fun x => by simp [hp, hq]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨Polynomial.C c, fun x => ?_⟩
    rw [Polynomial.eval_C]
    rfl
  star_mem' := by
    rintro f ⟨p,hp⟩
    refine ⟨p, fun x => ?_⟩
    change star (f x) = _
    exact (star_trivial _).trans (hp x)

private lemma poly_int (μ : Measure ℝ) [IsFiniteMeasure μ] (p : Polynomial ℝ) :
    Integrable (fun x => p.eval (y x)) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial]
    exact ((y^n).integrable μ).const_mul c

/-- Finite positive measures on the nonnegative axis coincide as soon
as their Stieltjes transforms coincide at all positive real shifts. -/
theorem unique (hp : ∀ᵐ x ∂μ, 0 ≤ x) (hq : ∀ᵐ x ∂ν, 0 ≤ x)
    (hg : ∀ s : ℝ, 0 < s → (∫ x, 1/(s+x) ∂μ) = ∫ x, 1/(s+x) ∂ν) :
    μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := algebra)
  · intro x z hx
    have hy : y ∈ algebra := ⟨Polynomial.X, fun _ => Polynomial.eval_X.symm⟩
    refine ⟨(toContinuousMapStarₐ ℝ) y, ?_, ?_⟩
    · exact ⟨_, StarSubalgebra.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
    · exact fun h => hx (y_inj h)
  · rintro f ⟨p, he⟩
    simp_rw [he]
    clear he
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      simp_rw [Polynomial.eval_add]
      rw [integral_add (poly_int μ p) (poly_int μ q), integral_add (poly_int ν p) (poly_int ν q),
        ip, iq]
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul]
      have h := all_equal hp hq hg n _ le_rfl
      simpa [F] using congrArg (fun r : ℝ => c*r) h

end Puthoff.Stieltjes

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Exact integration with an integer polynomial certificate
Coefficients are in ascending order. If Q ≥ d on [−1,1], the coefficient
one-norm of KP−QC bounds the error in replacing P/Q by C/K.
-/
noncomputable section
namespace StableBall.Quadrature
open MeasureTheory Set intervalIntegral

def peval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::r, t => (c:ℝ) + t*peval r t

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) (p : List ℤ) := p.map (a * ·)

def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (scale a q) (0::product p q)

def residual (K : ℤ) (p q c : List ℤ) := plus (scale K p) (scale (-1) (product q c))

def mag : List ℤ → ℤ
  | [] => 0
  | a::p => |a| + mag p

private theorem eval_plus (p q : List ℤ) (t : ℝ) :
    peval (plus p q) t = peval p t + peval q t := by
  induction p generalizing q with
  | nil => simp [plus, peval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, peval]
    | cons b q => simp [plus, peval, ih]; ring

private theorem eval_scale (a : ℤ) (p : List ℤ) (t : ℝ) :
    peval (scale a p) t = a * peval p t := by
  induction p with
  | nil => simp [peval, scale]
  | cons b p ih =>
    change ((a*b:ℤ):ℝ) + t*peval (scale a p) t = a*((b:ℝ)+t*peval p t)
    rw [Int.cast_mul, ih]; ring

private theorem eval_product (p q : List ℤ) (t : ℝ) :
    peval (product p q) t = peval p t * peval q t := by
  induction p with
  | nil => simp [peval, product]
  | cons a p ih =>
    simp [product, eval_plus, eval_scale, peval, ih]
    ring

private theorem eval_residual (K : ℤ) (p q c : List ℤ) (t : ℝ) :
    peval (residual K p q c) t = K*peval p t - peval q t*peval c t := by
  simp [residual, eval_plus, eval_scale, eval_product]
  ring

private theorem mag_nonneg (p : List ℤ) : 0 ≤ mag p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact add_nonneg (abs_nonneg _) ih

private theorem abs_peval (p : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |peval p t| ≤ (mag p : ℝ) := by
  induction p with
  | nil => simp [peval, mag]
  | cons a p ih =>
    calc
      _ ≤ |(a:ℝ)| + |t| * |peval p t| := by simpa [peval, abs_mul] using abs_add_le (a:ℝ) (t*peval p t)
      _ ≤ |(a:ℝ)| + 1*(mag p : ℝ) := by gcongr
      _ = _ := by simp [mag]

theorem continuous_peval (p : List ℤ) : Continuous (peval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

def powerMean (n : ℕ) : ℚ := (1-(-1 : ℚ)^(n+1))/(2*(n+1))
def polynomialMean : List ℤ → ℕ → ℚ
  | [], _ => 0
  | a::p, n => a*powerMean n + polynomialMean p (n+1)

private theorem monomial_integral (n : ℕ) :
    (∫ t in (-1:ℝ)..1, t^n) = 2*(powerMean n : ℝ) := by
  rw [integral_pow]
  unfold powerMean
  push_cast
  field_simp
  ring

private theorem integral_peval (p : List ℤ) (n : ℕ) :
    (∫ t in (-1:ℝ)..1, t^n * peval p t) = 2*(polynomialMean p n : ℝ) := by
  induction p generalizing n with
  | nil => simp [peval, polynomialMean]
  | cons a p ih =>
    have e : (fun t : ℝ => t^n * peval (a::p) t) =
       fun t : ℝ => (a:ℝ)*t^n + t^(n+1)*peval p t := by
      ext t; simp only [peval, pow_succ]; ring
    have hi : Continuous (fun t : ℝ => (a:ℝ)*t^n) := by fun_prop
    have hj : Continuous (fun t : ℝ => t^(n+1)*peval p t) := (continuous_id.pow _).mul (continuous_peval p)
    rw [e, intervalIntegral.integral_add (hi.intervalIntegrable (μ := volume) _ _)
      (hj.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, monomial_integral, ih]
    simp only [polynomialMean, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
    ring

/-- Exact error estimate for the mean integral of a rational function. -/
theorem rational_mean_bound (K d E : ℤ) (p q c : List ℤ)
    (hK : 0 < K) (hd : 0 < d) (hE : 0 < E)
    (denom : ∀ t ∈ Icc (-1:ℝ) 1, (d:ℝ) ≤ peval q t)
    (err : mag (residual K p q c) * E ≤ K*d) :
    |(∫ t in (-1:ℝ)..1, peval p t / peval q t)/2 - (polynomialMean c 0 : ℝ)/K| ≤ 1/(E:ℝ) := by
  have Kp : (0:ℝ) < K := by exact_mod_cast hK
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have Ep : (0:ℝ) < E := by exact_mod_cast hE
  have er : (mag (residual K p q c) : ℝ)*(E:ℝ) ≤ K*d := by exact_mod_cast err
  have point (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      |peval p t / peval q t - peval c t / K| ≤ 1/(E:ℝ) := by
    have qpos := lt_of_lt_of_le dp (denom t ht)
    have h := abs_peval (residual K p q c) (abs_le.mpr ht)
    rw [eval_residual] at h
    have id : peval p t / peval q t - peval c t / K =
        ((K:ℝ)*peval p t-peval q t*peval c t)/(peval q t*K) := by field_simp
    rw [id, abs_div, abs_of_pos (mul_pos qpos Kp), div_le_div_iff₀ (mul_pos qpos Kp) Ep]
    calc
      _ ≤ (mag (residual K p q c):ℝ)*E := mul_le_mul_of_nonneg_right h Ep.le
      _ ≤ K*d := er
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (denom t ht) Kp.le]
  have ord : (-1:ℝ) ≤ 1 := by norm_num
  have iP := ((continuous_peval p).continuousOn.div (continuous_peval q).continuousOn
    (fun t ht => (lt_of_lt_of_le dp (denom t ht)).ne')).intervalIntegrable_of_Icc ord (μ := volume)
  have iC := ((continuous_peval c).div_const (K:ℝ)).intervalIntegrable (μ := volume) (-1) 1
  have iE := (continuous_const (y:=1/(E:ℝ))).intervalIntegrable (μ := volume) (-1) 1
  have hi := intervalIntegral.integral_mono_on ord iP (iC.add iE)
    (fun x hx => by dsimp; linarith only [(abs_le.mp (point x hx)).2])
  have lo := intervalIntegral.integral_mono_on ord (iC.sub iE) iP
    (fun x hx => by dsimp; linarith only [(abs_le.mp (point x hx)).1])
  rw [intervalIntegral.integral_add iC iE, intervalIntegral.integral_const,
      intervalIntegral.integral_div] at hi
  rw [intervalIntegral.integral_sub iC iE, intervalIntegral.integral_const,
      intervalIntegral.integral_div] at lo
  have hC := integral_peval c 0
  simp only [pow_zero, one_mul] at hC
  rw [hC] at hi lo
  simp only [smul_eq_mul] at hi lo
  simp only [Pi.div_apply, mul_div_assoc] at hi lo
  apply abs_le.mpr
  constructor <;> linarith only [hi,lo]

end StableBall.Quadrature

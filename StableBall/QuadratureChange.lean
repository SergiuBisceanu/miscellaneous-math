import StableBall.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Rational meridian coordinates
On x∈[0,1] put y=(1−x²)/(1+x²). Centering x=(1+t)/2 expresses the eight
meridian integrals as means of rational polynomials on [−1,1].
-/
noncomputable section
namespace StableBall.Quadrature
open MeasureTheory Set Real intervalIntegral

def center (t : ℝ) := (t+1)/2
def P (x : ℝ) := 1+x^2
def M (x : ℝ) := 57*P x-21*x
def U (x : ℝ) := 57+36*x^2
def V (x : ℝ) := 36+57*x^2
def H (x : ℝ) := U x*V x+3906*x^2

def denominator (t : ℝ) :=
  let x := center t
  2^20*(1+x)^4 * (M x)^4 * U x * V x * H x

def numerator (l k : ℕ) (t : ℝ) :=
  let x := center t
  2^20 * 16 * (50:ℝ)^(4*l) * x * (P x)^(4*l-2*k) * (1-x^2)^(2*k) *
    (if l=1 then U x*V x*H x else 1)

def meridianY (x : ℝ) := (1-x^2)/P x
private def meridianDeriv (x : ℝ) := -4*x/(P x)^2

private theorem p_pos (x : ℝ) : 0 < P x := by unfold P; positivity
private theorem m_lower (x : ℝ) (hx : x ≤ 1) : 36 ≤ M x := by
  unfold M P
  nlinarith [sq_nonneg x]
private theorem u_lower (x : ℝ) : 36 ≤ U x := by unfold U; nlinarith [sq_nonneg x]
private theorem v_lower (x : ℝ) : 36 ≤ V x := by unfold V; nlinarith [sq_nonneg x]
private theorem h_lower (x : ℝ) : 36^2 ≤ H x := by
  have huv := mul_le_mul (u_lower x) (v_lower x) (by norm_num : (0:ℝ) ≤ 36)
    (by linarith [u_lower x] : 0 ≤ U x)
  unfold H
  nlinarith [sq_nonneg x]

theorem denominator_lower (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    (2^20 * 36^8 : ℝ) ≤ denominator t := by
  obtain ⟨hl,hu⟩ := ht
  have h₀ : 0 ≤ center t := by unfold center; linarith
  have h₁ : center t ≤ 1 := by unfold center; linarith
  have hM := m_lower _ h₁
  have hU := u_lower (center t)
  have hV := v_lower (center t)
  have hH := h_lower (center t)
  unfold denominator
  dsimp only
  calc
    _ = 2^20 * (1:ℝ)^4 * 36^4 * 36 * 36 * 36^2 := by norm_num
    _ ≤ _ := by gcongr; linarith

private theorem meridian_hasDeriv (x : ℝ) : HasDerivAt meridianY (meridianDeriv x) x := by
  have hx := (hasDerivAt_id x).pow 2
  have e := ((hasDerivAt_const x (1:ℝ)).sub hx).div ((hasDerivAt_const x (1:ℝ)).add hx)
      (by change P x ≠ 0; exact (p_pos x).ne')
  convert e using 1
  unfold meridianDeriv P
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  ring

private theorem radius_eq {x : ℝ} (hx : 0 ≤ x) :
    jacRadius (meridianY x) = 2*x/P x := by
  have hP := (p_pos x).ne'
  have e : 1 - (meridianY x)^2 = (2*x/P x)^2 := by
    unfold meridianY
    field_simp
    unfold P
    ring
  unfold jacRadius
  rw [e, Real.sqrt_sq (div_nonneg (by positivity) (p_pos _).le)]

private theorem meridian_h4 {x : ℝ} (hx : 0 ≤ x) :
    jacAxialH (meridianY x)^4 = (1+x)^4*(M x)^4 / (4*50^4*(P x)^6) := by
  have hP := (p_pos x).ne'
  have h : 0 ≤ (1+jacRadius (meridianY x))/2 := by
    have := Real.sqrt_nonneg (1-(meridianY x)^2)
    unfold jacRadius
    linarith
  unfold jacAxialH
  rw [mul_pow, show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt h, radius_eq hx]
  have e₁ : (1+2*x/P x)/2 = (1+x)^2/(2*P x) := by
    field_simp
    unfold P
    ring
  have e₂ : 57/50 - 21/100*(2*x/P x) = M x/(50*P x) := by
    unfold M
    field_simp
    ring
  rw [e₁,e₂]
  simp only [div_pow, mul_pow]
  field_simp
  ring

private theorem meridian_j {x : ℝ} (hx : 0 ≤ x) :
    jacAxialJ (meridianY x) = U x*V x*H x/(50^4*(P x)^4) := by
  have hP := (p_pos x).ne'
  unfold jacAxialJ
  rw [radius_eq hx]
  field_simp
  unfold H U V P
  ring

def meridianWeight (l : ℕ) := if l=1 then jacWeight₁ else jacWeight₂

private theorem weight_cont (l : ℕ) : Continuous (meridianWeight l) := by
  have cH : Continuous jacAxialH := by unfold jacAxialH jacRadius; fun_prop
  have cJ : Continuous jacAxialJ := by unfold jacAxialJ jacRadius; fun_prop
  unfold meridianWeight
  split
  · exact (cH.pow 4).inv₀ (fun x => (pow_pos (jacAxialH_pos x) _).ne')
  · exact ((cH.pow 4).mul cJ).inv₀ (fun x => (mul_pos (pow_pos (jacAxialH_pos x) _) (jacAxialJ_pos x)).ne')

private theorem transformed_value (l k : ℕ) (hl : l=1 ∨ l=2) (hk : k≤2*l)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    meridianWeight l (meridianY x) * ((meridianY x)^2)^k * (4*x/(P x)^2) =
    numerator l k (2*x-1) / denominator (2*x-1) := by
  have hP := (p_pos x).ne'
  have hx' : (1+x) ≠ 0 := by linarith [hx.1]
  have hM : M x ≠ 0 := by linarith [m_lower x hx.2]
  have hU : U x ≠ 0 := by linarith [u_lower x]
  have hV : V x ≠ 0 := by linarith [v_lower x]
  have hH : H x ≠ 0 := by linarith [h_lower x]
  have hs : center (2*x-1)=x := by unfold center; ring
  have w₁ : meridianWeight 1 (meridianY x) =
      ((1+x)^4 * M x^4 / (4*50^4*P x^6))⁻¹ := by
    change (jacAxialH _ ^ 4)⁻¹ = _
    rw [meridian_h4 hx.1]
  have w₂ : meridianWeight 2 (meridianY x) =
      (((1+x)^4 * M x^4 / (4*50^4*P x^6))*(U x*V x*H x/(50^4*P x^4)))⁻¹ := by
    change (jacAxialH _ ^ 4 * jacAxialJ _)⁻¹ = _
    rw [meridian_h4 hx.1, meridian_j hx.1]
  rcases hl with rfl|rfl <;> interval_cases k <;>
    simp only [w₁,w₂,numerator,denominator,hs,if_neg (by decide : (2:ℕ)≠1)] <;>
    simp only [meridianY] <;> norm_num1 <;> try simp only [if_true]
  all_goals field_simp; ring

/-- Each meridian moment is half an integral in the centered rational coordinate. -/
theorem meridian_change (l k : ℕ) (hl : l=1 ∨ l=2) (hk : k≤2*l) :
    jacMeridianMoment (meridianWeight l) k =
     (∫ t in (-1:ℝ)..1, numerator l k t / denominator t) / 2 := by
  let G := fun y : ℝ => meridianWeight l y * (y^2)^k
  have hG : Continuous G := (weight_cont l).mul ((continuous_id.pow 2).pow k)
  have hd : Continuous meridianDeriv := by
    unfold meridianDeriv P
    fun_prop (disch := (intro x; positivity))
  have hc := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (fun x _ => meridian_hasDeriv x) hd.continuousOn hG
  have e₀ : meridianY 0 = 1 := by norm_num [meridianY,P]
  have e₁ : meridianY 1 = 0 := by norm_num [meridianY,P]
  rw [e₀,e₁] at hc
  have hsym := intervalIntegral.integral_symm (μ:=volume) (a:=(0:ℝ)) (b:=1) (f:=G)
  let F := fun t => numerator l k t / denominator t
  have he : (∫ x in (0:ℝ)..1, (G ∘ meridianY) x * meridianDeriv x) =
      -(∫ x in (0:ℝ)..1, F (2*x-1)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x h
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
    change G (meridianY x)*(-4*x/(P x)^2) = -(_)
    unfold F
    rw [← transformed_value l k hl hk x h]
    unfold G
    ring
  have hs := intervalIntegral.integral_comp_mul_sub F (a:=(0:ℝ)) (b:=1)
    (by norm_num : (2:ℝ) ≠ 0) 1
  norm_num only [mul_zero, mul_one, zero_sub, smul_eq_mul, show (2:ℝ)-1=1 by norm_num] at hs
  change (∫ y in (0:ℝ)..1, G y) = (∫ t in (-1:ℝ)..1, F t)/2
  linarith only [hc,he,hs,hsym]

end StableBall.Quadrature

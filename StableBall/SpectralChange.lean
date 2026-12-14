import StableBall.SpectralProfiles
import StableBall.Jacobian

/-! # The five spectral moments in rational coordinates
For x∈[0,1] we use y=Y/P² and r=R/P². These are the cosine and sine of
four times arctan x. The weight for uniform measure on y is 8xS/P³.
-/
noncomputable section
namespace StableBall.Spectral
open MeasureTheory Set Real intervalIntegral

def average (f : ℝ → ℝ) : ℝ := (∫ y in (-1:ℝ)..1, f y)/2
def legendre₂ (y : ℝ) := (3*y^2-1)/2
def w (y : ℝ) := weight (jacAxialJ y) (jacAxialH y)

def radialRoot (r : ℝ) := Real.sqrt ((1+r)/2)
def radialH (r : ℝ) := radialRoot r * (57/50-21/100*r)
def radialU (r : ℝ) := 513/625+441/10000*r^2
def radialV (r : ℝ) := radialU r+1953/5000*r^2
def radialJ (r : ℝ) := radialU r * radialV r
def hSlope (r : ℝ) := (57/50-21/100*r)/(4*radialRoot r) - 21/100*radialRoot r
def jSlope (r : ℝ) := 2*r*(441/10000*radialV r+4347/10000*radialU r)
def wSlope (r : ℝ) := (jSlope r-5*radialJ r*hSlope r/radialH r)/radialH r^5

def h₂ := average (fun y => jacAxialH y * legendre₂ y)
def w₂ := average (fun y => w y * legendre₂ y)
def Dh := average (fun y => y^2 * hSlope (jacRadius y)^2)
def Dw := average (fun y => y^2 * wSlope (jacRadius y)^2)
def mass := average w

private def coord (x : ℝ) := Y x / (P x)^2
private def dens (x : ℝ) := 8*x*S x/(P x)^3

private theorem pPos (x : ℝ) : 0 < P x := by unfold P; positivity
private theorem sNonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : 0 ≤ S x := by
  unfold S; nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
private theorem tPos {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : 0 < T x := by
  unfold T S; nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2), h.1]
private theorem lPos {x : ℝ} (_h : x ∈ Icc (0:ℝ) 1) : 0 < L x := by
  have hr : R x ≤ P x^2 := by
    have := sq_nonneg (S x-2*x)
    unfold R S P at *
    nlinarith
  unfold L
  nlinarith [pPos x, (show 1 ≤ P x by unfold P; nlinarith [sq_nonneg x])]

private theorem coord_deriv (x : ℝ) : HasDerivAt coord (-2*dens x) x := by
  have h₂ := (hasDerivAt_id x).pow 2
  have hs := (hasDerivAt_const x (1:ℝ)).sub h₂
  have hp := (hasDerivAt_const x (1:ℝ)).add h₂
  have hy := (hs.pow 2).sub (h₂.const_mul 4)
  have he := hy.div (hp.pow 2) (by change P x^2≠0; exact pow_ne_zero _ (pPos x).ne')
  convert he using 1
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq]
  unfold dens S P
  have hn : (1+x^2) ≠ 0 := by positivity
  field_simp
  ring

private theorem radius_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    jacRadius (coord x) = R x/P x^2 := by
  have hp := (pPos x).ne'
  have e : 1-coord x^2 = (R x/P x^2)^2 := by
    unfold coord
    field_simp
    unfold Y S R P S
    ring
  unfold jacRadius
  rw [e, Real.sqrt_sq]
  exact div_nonneg (by unfold R; exact mul_nonneg (by linarith [hx.1]) (sNonneg hx)) (sq_nonneg _)

private theorem root_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    radialRoot (jacRadius (coord x)) = T x/((Real.sqrt 2)*P x) := by
  have hp := (pPos x).ne'
  have ht := tPos hx
  have hP := pPos x
  unfold radialRoot
  rw [radius_coord x hx]
  have hr : 0 ≤ R x := by unfold R; exact mul_nonneg (by linarith [hx.1]) (sNonneg hx)
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  unfold T S R P S
  ring

private theorem h_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    jacAxialH (coord x) = T x*L x/(100*Real.sqrt 2*P x^3) := by
  change radialRoot (jacRadius (coord x)) * _ = _
  rw [root_coord x hx, radius_coord x hx]
  have hp := (pPos x).ne'
  unfold L
  field_simp
  ring

private theorem u_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    radialU (jacRadius (coord x)) = U x/(10000*P x^4) := by
  rw [radius_coord x hx]
  have hp := (pPos x).ne'
  unfold radialU U
  field_simp
  ring

private theorem v_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    radialV (jacRadius (coord x)) = V x/(10000*P x^4) := by
  unfold radialV
  rw [u_coord x hx, radius_coord x hx]
  have hp := (pPos x).ne'
  unfold U V
  field_simp
  ring

private theorem j_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    jacAxialJ (coord x) = U x*V x/(10^8*P x^8) := by
  change radialU _ * radialV _ = _
  rw [u_coord x hx, v_coord x hx]
  have hp := (pPos x).ne'
  field_simp
  ring

private theorem sqrt2_five : (Real.sqrt 2)^5 = 4*Real.sqrt 2 := by
  linear_combination ((Real.sqrt 2)^3+2*Real.sqrt 2)*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

private theorem w_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    w (coord x) = 400*Real.sqrt 2*P x^7*U x*V x/(T x^5*L x^5) := by
  unfold w weight
  rw [j_coord x hx, h_coord x hx]
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  have hl := (lPos hx).ne'
  simp only [div_pow,mul_pow,sqrt2_five]
  field_simp
  ring

private theorem hs_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    hSlope (jacRadius (coord x)) = Real.sqrt 2*D x/(400*P x*T x) := by
  unfold hSlope
  rw [root_coord x hx, radius_coord x hx]
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  unfold D L
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem js_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    jSlope (jacRadius (coord x)) = 2*R x*(441*V x+4347*U x)/(10^8*P x^6) := by
  unfold jSlope
  rw [v_coord x hx,u_coord x hx,radius_coord x hx]
  have hp := (pPos x).ne'
  field_simp
  ring

private theorem ws_coord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    wSlope (jacRadius (coord x)) = 200*Real.sqrt 2*P x^9*W x/(T x^7*L x^6) := by
  change (jSlope _-5*jacAxialJ (coord x)*hSlope _/jacAxialH (coord x))/jacAxialH (coord x)^5 = _
  rw [js_coord x hx,j_coord x hx,hs_coord x hx,h_coord x hx]
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  have hl := (lPos hx).ne'
  simp only [div_pow,mul_pow,sqrt2_five]
  unfold W
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), pow_succ (Real.sqrt 2) 2]
  ring

private theorem p₂_coord (x : ℝ) : legendre₂ (coord x)=Z x/(2*P x^4) := by
  unfold legendre₂ coord Z
  have hp := (pPos x).ne'
  field_simp

private theorem mean_eq (N Q : ℝ → ℝ) : mean N Q = ∫ x in (0:ℝ)..1, N x / Q x := by
  let F := fun t => N (X t)/Q (X t)
  have he : (∫ x in (0:ℝ)..1, F (2*x-1)) = ∫ x in (0:ℝ)..1, N x/Q x := by
    apply intervalIntegral.integral_congr
    intro x _
    have hx : X (2*x-1) = x := by unfold X; ring
    simp only [F,hx]
  have hs := intervalIntegral.integral_comp_mul_sub F (a:=(0:ℝ)) (b:=1)
    (by norm_num : (2:ℝ) ≠ 0) 1
  norm_num only [mul_zero,mul_one,zero_sub,smul_eq_mul,show (2:ℝ)-1=1 by norm_num] at hs
  change (∫ t in (-1:ℝ)..1, F t)/2 = _
  linarith only [hs,he]

private theorem substitute (G N Q : ℝ → ℝ) (c : ℝ) (hG : Continuous G)
    (e : ∀ x ∈ Icc (0:ℝ) 1, dens x * G (coord x) = c*(N x/Q x)) :
    average G = c*mean N Q := by
  have hd : Continuous (fun x => -2*dens x) := by
    unfold dens P S
    fun_prop (disch := (intro x; positivity))
  have hc := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (fun x _ => coord_deriv x) hd.continuousOn hG
  have e₀ : coord 0 = 1 := by norm_num [coord,P,Y,S]
  have e₁ : coord 1 = -1 := by norm_num [coord,P,Y,S]
  rw [e₀,e₁] at hc
  have hsym := intervalIntegral.integral_symm (μ:=volume) (a:=(-1:ℝ)) (b:=1) (f:=G)
  have hg : (∫ x in (0:ℝ)..1, (G ∘ coord) x * (-2*dens x)) =
         (-2*c)*(∫ x in (0:ℝ)..1, N x/Q x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    dsimp only [Function.comp_apply]
    linear_combination (-2)*(e x hx)
  unfold average
  rw [mean_eq]
  linarith only [hg,hc,hsym]

private theorem hCont : Continuous jacAxialH := by unfold jacAxialH jacRadius; fun_prop
private theorem jCont : Continuous jacAxialJ := by unfold jacAxialJ jacRadius; fun_prop
private theorem wCont : Continuous w := jCont.div (hCont.pow 5) (fun x => (pow_pos (jacAxialH_pos x) _).ne')
private theorem legCont : Continuous legendre₂ := by unfold legendre₂; fun_prop

private theorem hsCont : Continuous (fun y => hSlope (jacRadius y)) := by
  unfold hSlope radialRoot jacRadius
  fun_prop (disch := (intro x; positivity))

private theorem wsCont : Continuous (fun y => wSlope (jacRadius y)) := by
  have hj : Continuous (fun y => jSlope (jacRadius y)) := by
    unfold jSlope radialV radialU jacRadius
    fun_prop
  change Continuous (fun y =>
    (jSlope (jacRadius y)-5*jacAxialJ y*hSlope (jacRadius y)/jacAxialH y)/jacAxialH y^5)
  exact (hj.sub (((continuous_const.mul jCont).mul hsCont).div hCont
      (fun y => (jacAxialH_pos y).ne'))).div (hCont.pow 5) (fun y => (pow_pos (jacAxialH_pos y) _).ne')

theorem h₂_eq : h₂ = Real.sqrt 2*mean N₀ Q₀ := by
  apply substitute _ _ _ _ (hCont.mul legCont)
  intro x hx
  dsimp only
  rw [h_coord x hx,p₂_coord]
  unfold dens N₀ Q₀
  have hp := (pPos x).ne'
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem w₂_eq : w₂ = Real.sqrt 2*mean N₁ Q₁ := by
  apply substitute _ _ _ _ (wCont.mul legCont)
  intro x hx
  dsimp only
  rw [w_coord x hx,p₂_coord]
  unfold dens N₁ Q₁
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  have hl := (lPos hx).ne'
  field_simp
  ring

theorem Dh_eq : Dh = mean N₂ Q₂ := by
  rw [← one_mul (mean N₂ Q₂)]
  apply substitute _ _ _ _ ((continuous_id.pow 2).mul (hsCont.pow 2))
  intro x hx
  dsimp only [id_eq]
  rw [hs_coord x hx]
  unfold dens coord N₂ Q₂
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem Dw_eq : Dw = mean N₃ Q₃ := by
  rw [← one_mul (mean N₃ Q₃)]
  apply substitute _ _ _ _ ((continuous_id.pow 2).mul (wsCont.pow 2))
  intro x hx
  dsimp only [id_eq]
  rw [ws_coord x hx]
  unfold dens coord N₃ Q₃
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  have hl := (lPos hx).ne'
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

theorem mass_eq : mass = Real.sqrt 2*mean N₄ Q₄ := by
  apply substitute _ _ _ _ wCont
  intro x hx
  rw [w_coord x hx]
  unfold dens N₄ Q₄
  have hp := (pPos x).ne'
  have ht := (tPos hx).ne'
  have hl := (lPos hx).ne'
  field_simp
  ring

/-- Radial derivatives remain regular at both ends of the meridian. -/
theorem hSlope_hasDerivAt {r : ℝ} (hr : 0 ≤ r) : HasDerivAt radialH (hSlope r) r := by
  have ha := ((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id r)).div_const 2
  have hr' := ha.sqrt (by change (1+r)/2 ≠ 0; positivity)
  have hb := (hasDerivAt_const r (57/50:ℝ)).sub ((hasDerivAt_id r).const_mul (21/100))
  convert hr'.mul hb using 1
  change hSlope r = ((0+1)/2/(2*radialRoot r))*(57/50-21/100*r)+radialRoot r*(0-21/100*1)
  unfold hSlope
  ring

private theorem jSlope_hasDerivAt (r : ℝ) : HasDerivAt radialJ (jSlope r) r := by
  have hs := (hasDerivAt_id r).pow 2
  have hu := (hasDerivAt_const r (513/625:ℝ)).add (hs.const_mul (441/10000))
  have hv := hu.add (hs.const_mul (1953/5000))
  convert hu.mul hv using 1
  unfold jSlope radialV radialU
  simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  ring

theorem wSlope_hasDerivAt {r : ℝ} (hr : 0 ≤ r) (hh : radialH r ≠ 0) :
    HasDerivAt (fun s => radialJ s/radialH s^5) (wSlope r) r := by
  have hd := (jSlope_hasDerivAt r).div ((hSlope_hasDerivAt hr).pow 5) (pow_ne_zero 5 hh)
  convert hd using 1
  unfold wSlope
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem radius_deriv {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt jacRadius (-y/jacRadius y) y := by
  have hr : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]
  have he := ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).pow 2)).sqrt (by exact hr.ne')
  convert he using 1
  unfold jacRadius
  simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
  ring

theorem h_energy_density {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    (1-y^2)*(deriv jacAxialH y)^2 = y^2*hSlope (jacRadius y)^2 := by
  have hr : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]
  have hh : HasDerivAt jacAxialH (hSlope (jacRadius y)*(-y/jacRadius y)) y :=
    (hSlope_hasDerivAt (r:=jacRadius y) (Real.sqrt_nonneg _)).comp (h:=jacRadius) y (radius_deriv hy)
  rw [hh.deriv]
  rw [← Real.sq_sqrt hr.le]
  change jacRadius y ^2*(hSlope (jacRadius y)*(-y/jacRadius y))^2 = _
  have hn : jacRadius y ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp

theorem w_energy_density {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    (1-y^2)*(deriv w y)^2 = y^2*wSlope (jacRadius y)^2 := by
  have hr : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]
  have hh : HasDerivAt w (wSlope (jacRadius y)*(-y/jacRadius y)) y :=
    (wSlope_hasDerivAt (r:=jacRadius y) (Real.sqrt_nonneg _) (jacAxialH_pos y).ne').comp (h:=jacRadius) y (radius_deriv hy)
  rw [hh.deriv]
  rw [← Real.sq_sqrt hr.le]
  change jacRadius y ^2*(wSlope (jacRadius y)*(-y/jacRadius y))^2 = _
  have hn : jacRadius y ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp

private theorem average_congr_open {f g : ℝ → ℝ}
    (h : ∀ y ∈ Ioo (-1:ℝ) 1, f y = g y) : average f = average g := by
  unfold average
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=(-1:ℝ)) (b:=1)] with y hy
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro hy'
  apply h
  change y ∈ Ioo (-1:ℝ) 1
  exact Eq.mpr hy hy'

theorem Dh_gradient : average (fun y => (1-y^2)*(deriv jacAxialH y)^2) = Dh :=
  average_congr_open (fun _ hy => h_energy_density hy)

theorem Dw_gradient : average (fun y => (1-y^2)*(deriv w y)^2) = Dw :=
  average_congr_open (fun _ hy => w_energy_density hy)

end StableBall.Spectral

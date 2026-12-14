import StableBall.Jacobian
import StableBall.Forms

/-! Transport of the angular integrals to a sphere with uniform Hopf image. -/
noncomputable section
namespace StableBall
open MeasureTheory Set

variable {U : Type*} [MeasurableSpace U] {ν : Measure U} {b c : ℝ}

/-- Coordinates are absolute height and the squared cosine of azimuth. -/
structure Frame (ν : Measure U) (b c : ℝ) where
  y : U → ℝ
  v : U → ℝ
  hy : ∀ u, y u ∈ Icc 0 1
  hv : ∀ u, v u ∈ Icc 0 1
  uniform : ∀ f : ℝ × ℝ → ℝ, Continuous f →
    (∫ u, f (y u, v u) ∂ν) = jacSphereMean f
  left : 0 ≤ b
  right : 0 ≤ c
  triangle : b + c ≤ 1

namespace Frame
variable (P : Frame ν b c)

def J (u : U) := jacobianQuartic b c (P.y u ^ 2) (P.v u)
def j (u : U) := jacAxialJ (P.y u)
def h (u : U) := jacAxialH (P.y u)

theorem ratio (u : U) : 5 * P.j u ≤ 6 * P.J u := by
  obtain ⟨hl,hu⟩ := P.hy u
  have hz : P.y u ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hl hu⟩
  have e := jacobian_five_sixths P.left P.right P.triangle hz (P.hv u)
  unfold j J
  rw [jacAxialJ_eq (P.y u) (P.v u) hl hu]
  linarith

private theorem contJ : Continuous (fun p : ℝ × ℝ => jacAxialJ p.1) := by
  unfold jacAxialJ jacRadius
  fun_prop

private theorem contH : Continuous (fun p : ℝ × ℝ => jacAxialH p.1) := by
  unfold jacAxialH jacRadius
  fun_prop

theorem normalization : (∫ u, weight (P.j u) (P.h u) * P.h u ∂ν) = 4/3 := by
  refine (P.uniform (fun p => weight (jacAxialJ p.1) (jacAxialH p.1) * jacAxialH p.1) ?_).trans
    jacAxial_model
  exact (contJ.div (contH.pow 5) (fun p => pow_ne_zero _ (jacAxialH_pos p.1).ne')).mul contH

theorem integrated_gain (hm : JacMomentBounds jacMeridianMoments) :
    0.00285 * tilt b c + 0.0127 * (1-anisotropy b c) ≤
      ∫ u, gain (P.J u) (P.j u) (P.h u) ∂ν := by
  let f := fun p : ℝ × ℝ => gain (jacobianQuartic b c (p.1^2) p.2)
    (jacAxialJ p.1) (jacAxialH p.1)
  have hc : Continuous f := by
    have hc₀ : Continuous (fun p : ℝ × ℝ => jacobianQuartic b c (p.1^2) p.2) := by
      unfold jacobianQuartic
      fun_prop
    have hd := hc₀.sub contJ
    exact (hd.div (continuous_const.mul (contH.pow 4)) (by
      intro p; have := jacAxialH_pos p.1; positivity)).sub
        ((continuous_const.mul (hd.pow 2)).div ((contH.pow 4).mul contJ) (by
          intro p; have := jacAxialH_pos p.1; have := jacAxialJ_pos p.1; positivity))
  refine le_trans ?_ ((jacobian_gain P.left P.right P.triangle hm).trans_eq (P.uniform f hc).symm)
  unfold tilt anisotropy jacDeficit
  exact le_of_eq (by ring)

end Frame
variable [IsProbabilityMeasure ν] [TopologicalSpace U] [CompactSpace U] [BorelSpace U]

theorem angular_of_continuous {d J j h : U → ℝ} (hd : ∀ u, 0 < d u)
    (hj : ∀ u, 0 < j u) (hh : ∀ u, 0 < h u) (ratio : ∀ u, 5*j u ≤ 6*J u)
    (cd : Continuous d) (cJ : Continuous J) (cj : Continuous j) (ch : Continuous h) :
    Angular ν d J j h := by
  have cw : Continuous (fun u => weight (j u) (h u)) :=
    cj.div (ch.pow 5) (fun u => pow_ne_zero _ (hh u).ne')
  have cg : Continuous (fun u => gain (J u) (j u) (h u)) := by
    have Δ := cJ.sub cj
    exact (Δ.div (continuous_const.mul (ch.pow 4)) (by
      intro u; have := hh u; positivity)).sub
        ((continuous_const.mul (Δ.pow 2)).div ((ch.pow 4).mul cj) (by
          intro u; have := hh u; have := hj u; positivity))
  have comp : ∀ {f : U → ℝ}, Continuous f → Integrable f ν := fun {f} hf =>
    hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact
  exact ⟨hd,hj,hh,ratio,comp (cJ.div (cd.pow 4) (fun u => pow_ne_zero _ (hd u).ne')),
    comp (cw.mul ch), comp cg, comp (cw.mul cd)⟩

end StableBall

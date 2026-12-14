import StableBall.SpectralProfiles
import StableBall.SpectralData

/-! Spectral moment bounds for the axial weight. -/
noncomputable section
namespace StableBall.Spectral
open StableBall.Quadrature Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem floor_bounds (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    1 ≤ P (X t) ∧ 1 ≤ T (X t) ∧ 93 ≤ L (X t) := by
  let x := X t
  have hx : 0 ≤ x := by unfold x X; linarith [ht.1]
  have hx' : x ≤ 1 := by unfold x X; linarith [ht.2]
  have hp : 1 ≤ P x := by unfold P; nlinarith
  have hr : R x ≤ P x ^ 2 := by
    rw [← sub_nonneg, show P x ^ 2 - R x = (1-2*x-x^2)^2 by unfold P R S; ring]
    exact sq_nonneg _
  refine ⟨hp, ?_, ?_⟩
  · change 1 ≤ 1-x^2+2*x
    nlinarith
  · change 93 ≤ 114*P x^2-21*R x
    nlinarith

private theorem bound {p q c : List ℤ} {N Q : ℝ → ℝ} {d : ℤ} (scale : ℝ) (lo : ℤ)
    (hs : 0 < scale) (hd : 0 < d)
    (num : ∀ t, peval p t = scale * N (X t))
    (den : ∀ t, peval q t = scale * Q (X t))
    (floorBound : ∀ t ∈ Icc (-1:ℝ) 1, (d:ℝ) ≤ scale * Q (X t))
    (res : mag (residual K p q c) * E ≤ K*d)
    (ml : (lo:ℚ)/10000000 + 1/(E:ℚ) ≤ polynomialMean c 0/(K:ℚ))
    (mh : polynomialMean c 0/(K:ℚ) ≤ ((lo+3:ℤ):ℚ)/10000000-1/(E:ℚ)) :
    (lo:ℝ)/10000000 ≤ mean N Q ∧ mean N Q ≤ ((lo+3:ℤ):ℝ)/10000000 := by
  have h := rational_mean_bound K d E p q c (by decide) hd (by decide)
    (fun t ht => by rw [den]; exact floorBound t ht) res
  simp_rw [num, den, mul_div_mul_left _ _ hs.ne'] at h
  have a : (lo:ℝ)/10000000+1/(E:ℝ) ≤ (polynomialMean c 0:ℝ)/(K:ℝ) := by exact_mod_cast ml
  have b : (polynomialMean c 0:ℝ)/(K:ℝ) ≤ ((lo+3:ℤ):ℝ)/10000000-1/(E:ℝ) := by exact_mod_cast mh
  have hh := abs_le.mp h
  unfold mean
  constructor <;> linarith only [hh.1, hh.2, a, b]

private theorem eval_p0 (t : ℝ) :
    peval p0 t = 1048576 * N₀ (X t) := by
  norm_num only [p0,peval,Int.cast_ofNat,Int.cast_neg,N₀,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

private theorem eval_q0 (t : ℝ) :
    peval q0 t = 1048576 * Q₀ (X t) := by
  norm_num only [q0,peval,Int.cast_ofNat,Int.cast_neg,Q₀,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

theorem enclosure0 :
    (-57144:ℝ)/10000000 ≤ mean N₀ Q₀ ∧ mean N₀ Q₀ ≤ (-57141:ℝ)/10000000 := by
  have B : ∀ t ∈ Icc (-1:ℝ) 1, (floor0:ℝ) ≤ 1048576 * Q₀ (X t) := by
    intro t ht
    obtain ⟨hp, ht', hl⟩ := floor_bounds t ht
    rw [show (floor0:ℝ) = 1048576 * (400*(1:ℝ)^10) by norm_num [floor0], Q₀]
    gcongr
  have h := bound 1048576 (-57144) (by norm_num) (by decide)
    eval_p0 eval_q0 B residual0 meanLo0 meanHi0
  norm_num at h ⊢
  exact h

private theorem eval_p1 (t : ℝ) :
    peval p1 t = 1073741824 * N₁ (X t) := by
  norm_num only [p1,peval,Int.cast_ofNat,Int.cast_neg,N₁,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

private theorem eval_q1 (t : ℝ) :
    peval q1 t = 1073741824 * Q₁ (X t) := by
  norm_num only [q1,peval,Int.cast_ofNat,Int.cast_neg,Q₁,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

theorem enclosure1 :
    (-169196:ℝ)/10000000 ≤ mean N₁ Q₁ ∧ mean N₁ Q₁ ≤ (-169193:ℝ)/10000000 := by
  have B : ∀ t ∈ Icc (-1:ℝ) 1, (floor1:ℝ) ≤ 1073741824 * Q₁ (X t) := by
    intro t ht
    obtain ⟨hp, ht', hl⟩ := floor_bounds t ht
    rw [show (floor1:ℝ) = 1073741824 * ((1:ℝ)^5*93^5) by norm_num [floor1], Q₁]
    gcongr
  have h := bound 1073741824 (-169196) (by norm_num) (by decide)
    eval_p1 eval_q1 B residual1 meanLo1 meanHi1
  norm_num at h ⊢
  exact h

private theorem eval_p2 (t : ℝ) :
    peval p2 t = 4194304 * N₂ (X t) := by
  norm_num only [p2,peval,Int.cast_ofNat,Int.cast_neg,N₂,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

private theorem eval_q2 (t : ℝ) :
    peval q2 t = 4194304 * Q₂ (X t) := by
  norm_num only [q2,peval,Int.cast_ofNat,Int.cast_neg,Q₂,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

theorem enclosure2 :
    (42927:ℝ)/10000000 ≤ mean N₂ Q₂ ∧ mean N₂ Q₂ ≤ (42930:ℝ)/10000000 := by
  have B : ∀ t ∈ Icc (-1:ℝ) 1, (floor2:ℝ) ≤ 4194304 * Q₂ (X t) := by
    intro t ht
    obtain ⟨hp, ht', hl⟩ := floor_bounds t ht
    rw [show (floor2:ℝ) = 4194304 * (160000*(1:ℝ)^9*1^2) by norm_num [floor2], Q₂]
    gcongr
  have h := bound 4194304 (42927) (by norm_num) (by decide)
    eval_p2 eval_q2 B residual2 meanLo2 meanHi2
  norm_num at h ⊢
  exact h

private theorem eval_p3 (t : ℝ) :
    peval p3 t = 75557863725914323419136 * N₃ (X t) := by
  norm_num only [p3,peval,Int.cast_ofNat,Int.cast_neg,N₃,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

private theorem eval_q3 (t : ℝ) :
    peval q3 t = 75557863725914323419136 * Q₃ (X t) := by
  norm_num only [q3,peval,Int.cast_ofNat,Int.cast_neg,Q₃,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

theorem enclosure3 :
    (1784798:ℝ)/10000000 ≤ mean N₃ Q₃ ∧ mean N₃ Q₃ ≤ (1784801:ℝ)/10000000 := by
  have B : ∀ t ∈ Icc (-1:ℝ) 1, (floor3:ℝ) ≤ 75557863725914323419136 * Q₃ (X t) := by
    intro t ht
    obtain ⟨hp, ht', hl⟩ := floor_bounds t ht
    rw [show (floor3:ℝ) = 75557863725914323419136 * ((1:ℝ)^14*93^12) by norm_num [floor3], Q₃]
    gcongr
  have h := bound 75557863725914323419136 (1784798) (by norm_num) (by decide)
    eval_p3 eval_q3 B residual3 meanLo3 meanHi3
  norm_num at h ⊢
  exact h

private theorem eval_p4 (t : ℝ) :
    peval p4 t = 1073741824 * N₄ (X t) := by
  norm_num only [p4,peval,Int.cast_ofNat,Int.cast_neg,N₄,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

private theorem eval_q4 (t : ℝ) :
    peval q4 t = 1073741824 * Q₄ (X t) := by
  norm_num only [q4,peval,Int.cast_ofNat,Int.cast_neg,Q₄,W,Z,U,V,D,L,R,Y,T,P,S,X]
  ring

theorem enclosure4 :
    (10285327:ℝ)/10000000 ≤ mean N₄ Q₄ ∧ mean N₄ Q₄ ≤ (10285330:ℝ)/10000000 := by
  have B : ∀ t ∈ Icc (-1:ℝ) 1, (floor4:ℝ) ≤ 1073741824 * Q₄ (X t) := by
    intro t ht
    obtain ⟨hp, ht', hl⟩ := floor_bounds t ht
    rw [show (floor4:ℝ) = 1073741824 * ((1:ℝ)^5*93^5) by norm_num [floor4], Q₄]
    gcongr
  have h := bound 1073741824 (10285327) (by norm_num) (by decide)
    eval_p4 eval_q4 B residual4 meanLo4 meanHi4
  norm_num at h ⊢
  exact h

end StableBall.Spectral

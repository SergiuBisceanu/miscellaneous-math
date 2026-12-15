import FourteenCovers.Residual
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The three traceless directions attached to a pair of lifts

The coefficient ring B can be split. All calculations, including the
independence test, are over a commutative ring. The parameters satisfy
tr R = 0, tr T = x, tr(RT) = −1 and x² = x+1.
-/

namespace FourteenCovers.AxisMatrices

abbrev Mat (B : Type*) := Matrix (Fin 2) (Fin 2) B

variable {B : Type*} [CommRing B]

/-- Matrix conjugation for a determinant-one lift. -/
def ad (A : Mat B) : Mat B →ₗ[B] Mat B where
  toFun X := A * X * A.adjugate
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' c X := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem ad_apply (A X : Mat B) : ad A X = A * X * A.adjugate := rfl

def H (x : B) (T : Mat B) : Mat B := (2 : B) • T - x • (1 : Mat B)
def J (x : B) (R T : Mat B) : Mat B := R * H x T + 1

/-- All the arithmetic assumptions on R and T. -/
structure Pair (x : B) (R T : Mat B) : Prop where
  det_R : R.det = 1
  det_T : T.det = 1
  trace_R : R.trace = 0
  trace_T : T.trace = x
  trace_RT : (R*T).trace = -1
  root : x^2 = x+1

variable {x δ : B} {R T : Mat B}

theorem adjugate (A : Mat B) : A.adjugate = A.trace • (1 : Mat B) - A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

theorem square_of_det_one {A : Mat B} (hd : A.det = 1) :
    A * A = A.trace • A - 1 := by
  have eq := Matrix.mul_adjugate A
  rw [adjugate,mul_sub,mul_smul_comm,mul_one,hd,one_smul] at eq
  rw [← eq,sub_sub_cancel]

/-- The polar form of the quadratic matrix identity in size two. -/
theorem anticommutator (A D : Mat B) :
    A * D + D * A = A.trace • D + D.trace • A +
      ((A*D).trace - A.trace * D.trace) • (1 : Mat B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem ad_one {A : Mat B} (hd : A.det = 1) : ad A 1 = 1 := by
  rw [ad_apply,mul_one,Matrix.mul_adjugate,hd,one_smul]

theorem ad_self {A : Mat B} (hd : A.det = 1) : ad A A = A := by
  rw [ad_apply,mul_assoc,Matrix.mul_adjugate,hd,one_smul,mul_one]

theorem ad_mul {A : Mat B} (hd : A.det = 1) (X Y : Mat B) :
    ad A (X * Y) = ad A X * ad A Y := by
  rw [ad_apply,ad_apply,ad_apply,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc (A*X) A.adjugate A,Matrix.adjugate_mul,hd,one_smul,mul_one]

theorem half_of_double (hδ : 2 * δ = 1) {X Y : Mat B} (h : (2 : B) • X = Y) :
    X = δ • Y := by
  rw [← h,smul_smul,mul_comm,hδ,one_smul]

namespace Pair

variable (p : Pair x R T)
include p

theorem trace_H : (H x T).trace = 0 := by
  simp [H,p.trace_T,Matrix.trace_one]
  ring

theorem trace_RH : (R * H x T).trace = -2 := by
  rw [H,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,p.trace_RT,p.trace_R]
  simp [smul_eq_mul]

theorem trace_J : (J x R T).trace = 0 := by
  simp [J,p.trace_RH,Matrix.trace_one]

theorem square_R : R * R = -1 := by
  rw [square_of_det_one p.det_R,p.trace_R,zero_smul,zero_sub]

theorem square_T : T * T = x • T - 1 := by
  rw [square_of_det_one p.det_T,p.trace_T]

theorem square_H : H x T * H x T = (x-3) • (1 : Mat B) := by
  simp only [H,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,p.square_T]
  match_scalars <;> first | ring1 | linear_combination p.root

theorem exchange : T * R = x • R - 1 - R * T := by
  have eq := anticommutator R T
  rw [p.trace_R,p.trace_T,p.trace_RT,zero_smul,zero_add,zero_mul,sub_zero,
    neg_smul,one_smul,← sub_eq_add_neg] at eq
  exact eq_sub_of_add_eq' eq

theorem swap : H x T * R = (-2 : B) • (1 : Mat B) - R * H x T := by
  have eq := anticommutator R (H x T)
  rw [p.trace_R,p.trace_H,p.trace_RH,zero_smul,zero_smul,zero_add,zero_add,zero_mul,sub_zero] at eq
  exact eq_sub_of_add_eq' eq

theorem sandwich : T * R * T = R - T := by
  rw [p.exchange,sub_mul,sub_mul,smul_mul_assoc,one_mul,mul_assoc R T T,
    p.square_T,mul_sub,mul_smul_comm,mul_one]
  module

theorem ad_R_R : ad R R = R := ad_self p.det_R

theorem ad_R_H : ad R (H x T) = (2 : B) • R - H x T := by
  rw [ad_apply,adjugate,p.trace_R,zero_smul,zero_sub,mul_neg,mul_assoc,p.swap,
    mul_sub,mul_smul_comm,mul_one,← mul_assoc,p.square_R,neg_mul,one_mul]
  module

theorem ad_R_J : ad R (J x R T) = -J x R T := by
  rw [J,map_add,ad_one p.det_R,ad_mul p.det_R,p.ad_R_R,p.ad_R_H,
    mul_sub,mul_smul_comm,p.square_R]
  module

theorem ad_T_H : ad T (H x T) = H x T := by
  rw [H,map_sub,map_smul,map_smul,ad_self p.det_T,ad_one p.det_T]

theorem twice_ad_T_R : (2 : B) • ad T R =
    (x-1) • R + H x T - x • J x R T := by
  rw [ad_apply,adjugate,p.trace_T,mul_sub,mul_smul_comm,mul_one,p.sandwich,p.exchange,
    J,H,mul_sub,mul_smul_comm,mul_smul_comm,mul_one]
  match_scalars <;> first | ring1 | linear_combination p.root

theorem ad_T_R (hδ : 2 * δ = 1) :
    ad T R = δ • ((x-1) • R + H x T - x • J x R T) :=
  half_of_double hδ p.twice_ad_T_R

theorem mul_JH : J x R T * H x T = (x-3) • R + H x T := by
  rw [J,add_mul,mul_assoc,p.square_H,mul_smul_comm,mul_one,one_mul]

theorem twice_ad_T_J : (2 : B) • ad T (J x R T) =
    (2*x-1) • R - x • H x T + (x-1) • J x R T := by
  have act : ad T (J x R T) = ad T R * H x T + 1 := by
    rw [J,map_add,ad_mul p.det_T,p.ad_T_H,ad_one p.det_T]
  rw [act,smul_add,← smul_mul_assoc,p.twice_ad_T_R,sub_mul,add_mul,smul_mul_assoc,
    p.square_H,smul_mul_assoc,p.mul_JH,J]
  match_scalars <;> first | ring1 | linear_combination -p.root

theorem ad_T_J (hδ : 2 * δ = 1) :
    ad T (J x R T) = δ • ((2*x-1) • R - x • H x T + (x-1) • J x R T) :=
  half_of_double hδ p.twice_ad_T_J

theorem mul_RJ : R * J x R T = R - H x T := by
  rw [J,mul_add,← mul_assoc,p.square_R,neg_mul,one_mul,mul_one]
  module

theorem mul_JR : J x R T * R = H x T - R := by
  rw [J,add_mul,mul_assoc,p.swap,mul_sub,mul_smul_comm,mul_one,← mul_assoc,
    p.square_R,neg_mul,one_mul,one_mul]
  module

theorem square_J : J x R T * J x R T = (x-2) • (1 : Mat B) := by
  calc
    _ = J x R T * R * H x T + J x R T := by rw [J,mul_add,← mul_assoc,mul_one]
    _ = _ := by
      rw [p.mul_JR,sub_mul,p.square_H,J]
      module

theorem trace_HR : (H x T * R).trace = -2 := by
  rw [Matrix.trace_mul_comm,p.trace_RH]

theorem trace_JR : (J x R T * R).trace = 0 := by
  rw [p.mul_JR,Matrix.trace_sub,p.trace_H,p.trace_R,sub_zero]

theorem trace_JH : (J x R T * H x T).trace = 0 := by
  rw [p.mul_JH,Matrix.trace_add,Matrix.trace_smul,p.trace_H,p.trace_R,smul_zero,add_zero]

/-- The factor x−2 of the Gram determinant is already a unit over the
coefficient ring, including when that ring has zero divisors. -/
theorem inverse : (-x-1)*(x-2) = 1 := by
  linear_combination -p.root

theorem inverse_two (hδ : 2 * δ = 1) : (δ*(-x-1))*(2*(x-2)) = 1 := by
  rw [mul_mul_mul_comm,mul_comm δ,hδ,p.inverse,one_mul]

/-- Pair against R,H,J. Subtracting the first two equations isolates b,
and the third isolates c with the same invertible multiplier. -/
theorem independent (hδ : 2 * δ = 1) (a b c : B)
    (h : a • R + b • H x T + c • J x R T = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have pair (D : Mat B) :
      a * (R * D).trace + b * (H x T * D).trace + c * (J x R T * D).trace = 0 := by
    have e := congrArg Matrix.trace (congrArg (fun M => M * D) h)
    simpa only [add_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
      zero_mul,Matrix.trace_zero] using e
  have hR := pair R
  have hH := pair (H x T)
  have hJ := pair (J x R T)
  have tr : (1 : Mat B).trace = 2 := by simp [Matrix.trace_one]
  rw [p.square_R,Matrix.trace_neg,tr,p.trace_HR,p.trace_JR] at hR
  rw [p.trace_RH,p.square_H,Matrix.trace_smul,tr,smul_eq_mul,p.trace_JH] at hH
  rw [Matrix.trace_mul_comm R,Matrix.trace_mul_comm (H x T),p.trace_JR,p.trace_JH,
    p.square_J,Matrix.trace_smul,tr,smul_eq_mul] at hJ
  have cancel (t : B) (ht : 2*(x-2)*t = 0) : t = 0 := by
    have eq := congrArg (fun v => (δ*(-x-1))*v) ht
    simpa only [← mul_assoc,p.inverse_two hδ,one_mul,mul_zero] using eq
  have hb : b = 0 := cancel b (by linear_combination hH - hR)
  have hc : c = 0 := cancel c (by linear_combination hJ)
  refine ⟨?_,hb,hc⟩
  rw [hb] at hR
  have ha : 2*a = 0 := by linear_combination -hR
  rw [← one_mul a,← hδ,mul_comm (2:B) δ, mul_assoc,ha,mul_zero]

theorem linearIndependent (hδ : 2 * δ = 1) :
    LinearIndependent B ![R,H x T,J x R T] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fin.sum_univ_three] at ha
  obtain ⟨h0,h1,h2⟩ := p.independent hδ (a 0) (a 1) (a 2) ha
  fin_cases i <;> assumption

/-- For a traceless D, polarization gives the sum of JD and DJ. Their
difference follows by moving D past H and R. -/
theorem twice_J_mul (D : Mat B) (hd : D.trace = 0) :
    (2 : B) • (J x R T * D) =
      (J x R T * D).trace • (1 : Mat B) + (H x T * D).trace • R - (R * D).trace • H x T := by
  have polar (M : Mat B) (hm : M.trace = 0) :
      M * D + D * M = (M * D).trace • (1 : Mat B) := by
    rw [anticommutator,hm,hd,zero_smul,zero_smul,zero_add,zero_add,zero_mul,sub_zero]
  have sub : J x R T * D = (H x T * D).trace • R - (R * D).trace • H x T + D * J x R T := by
    conv_lhs =>
      rw [J,add_mul,mul_assoc R (H x T),eq_sub_of_add_eq (polar _ p.trace_H),mul_sub,
        mul_smul_comm,mul_one,← mul_assoc R D,eq_sub_of_add_eq (polar _ p.trace_R),
        sub_mul,smul_mul_assoc,one_mul,one_mul]
    conv_rhs => rw [J,mul_add D,← mul_assoc D R,mul_one]
    module
  rw [← polar _ p.trace_J,sub]
  module

/-- An explicit trace-dual reconstruction, without rank or field arguments. -/
theorem reconstruction (D : Mat B) (hd : D.trace = 0) :
    (2*(x-2)) • D =
      ((3-x)*(R*D).trace - (H x T*D).trace) • R +
      ((H x T*D).trace - (R*D).trace) • H x T + (J x R T*D).trace • J x R T := by
  have h := congrArg (fun M => J x R T * M) (p.twice_J_mul D hd)
  dsimp only at h
  rw [mul_smul_comm,← mul_assoc,p.square_J,smul_mul_assoc,one_mul,smul_smul,
    mul_sub (J x R T),mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one,p.mul_JR,p.mul_JH] at h
  rw [h]
  module

theorem spans (hδ : 2 * δ = 1) (D : Mat B) (hd : D.trace = 0) :
    ∃ a b c : B, a • R + b • H x T + c • J x R T = D := by
  have h := congrArg (fun M => (δ*(-x-1)) • M) (p.reconstruction D hd)
  dsimp only at h
  rw [smul_smul,p.inverse_two hδ,one_smul,smul_add,smul_add,smul_smul,smul_smul,smul_smul] at h
  exact ⟨_,_,_,h.symm⟩

end Pair

/-- Traceless matrices as a submodule of the matrix algebra. -/
abbrev Traceless (B : Type*) [CommRing B] := LinearMap.ker (Matrix.traceLinearMap (Fin 2) B B)

namespace Pair

variable (p : Pair x R T)

def triple : Fin 3 → Traceless B :=
  ![⟨R,p.trace_R⟩,⟨H x T,p.trace_H⟩,⟨J x R T,p.trace_J⟩]

theorem triple_sum (c : Fin 3 → B) :
    ((∑ i, c i • p.triple i : Traceless B) : Mat B) =
      c 0 • R + c 1 • H x T + c 2 • J x R T := by
  rw [Fin.sum_univ_three]
  rfl

theorem triple_independent (hδ : 2 * δ = 1) : LinearIndependent B p.triple := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e := p.triple_sum c
  rw [hc,Submodule.coe_zero] at e
  obtain ⟨h0,h1,h2⟩ := p.independent hδ _ _ _ e.symm
  fin_cases i <;> assumption

theorem triple_spans (hδ : 2 * δ = 1) :
    ⊤ ≤ Submodule.span B (Set.range p.triple) := by
  intro D _
  obtain ⟨a,b,c,h⟩ := p.spans hδ D D.property
  refine (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨![a,b,c],?_⟩
  apply Subtype.ext
  rw [p.triple_sum]
  exact h

/-- The basis exists over split and nonsplit residue algebras alike. -/
noncomputable def basis (hδ : 2 * δ = 1) : Module.Basis (Fin 3) B (Traceless B) :=
  Module.Basis.mk (p.triple_independent hδ) (p.triple_spans hδ)

theorem basis_apply (hδ : 2 * δ = 1) (i : Fin 3) :
    p.basis hδ i = p.triple i := Module.Basis.mk_apply _ _ _

end Pair

/-- Expand the fifth power before passing to the residue ring. For a trace
lifting the golden root, the complementary factor X²+X−1 reduces to 2x.
Thus only that factor needs to be inverted. -/
theorem fifth_expansion {A : Type*} [CommRing A] (q : A →+* B)
    (X t u : A) (M : Mat A) (hd : M.det = 1) (ht : M.trace = X)
    (ht2 : X^2 = 2 + t) (hu : u * (X^2+X-1) = 1)
    (hx : x^2 = x+1) (hx' : q X = x) (hδ : 2*δ = 1) :
    ∃ Y : Mat A, M^5 = -1 + (t^2+t-1) • Y ∧
      q.mapMatrix Y = δ • H x (q.mapMatrix M) := by
  let Y := M - (u*(X+1)) • (1 : Mat A)
  have scalar : (t^2+t-1)*(u*(X+1)) = X^3-2*X-1 := by
    have split : t^2+t-1 = (X^2-X-1)*(X^2+X-1) := by
      linear_combination -(t+X^2-1)*ht2
    rw [split,mul_mul_mul_comm,mul_comm (X^2+X-1),mul_assoc]
    linear_combination (X^2-X-1)*(X+1)*hu
  refine ⟨Y,?_,?_⟩
  · have cayley : M^2 = X • M - 1 := by rw [pow_two,square_of_det_one hd,ht]
    rw [fifth_power X t M ht2 cayley]
    unfold Y
    rw [smul_sub,smul_smul,scalar]
    module
  · have eq := congrArg q hu
    simp only [map_mul,map_sub,map_add,map_pow,map_one,hx',hx] at eq
    have coeff : 2 * (q u * (x+1)) = x := by
      linear_combination x*eq - 2*q u*hx
    have sm (r : A) (N : Mat A) : q.mapMatrix (r • N) = q r • q.mapMatrix N := by
      ext i j
      exact map_mul q r (N i j)
    apply half_of_double hδ
    unfold Y H
    rw [map_sub,sm,map_one,map_mul,map_add,map_one,hx',smul_sub,smul_smul,coeff]

namespace Pair

variable (p : Pair x R T)
include p

theorem cube_RT : (R*T)^3 = 1 := by
  have eq : (R*T)*(R*T) = -(R*T) - 1 := by
    rw [square_of_det_one (by rw [Matrix.det_mul,p.det_R,p.det_T,one_mul]),
      p.trace_RT,neg_smul,one_smul]
  rw [pow_succ,pow_two,eq,sub_mul,neg_mul,one_mul,eq]
  module

theorem fifth_T : T^5 = -1 := by
  have eq := fifth_power x (x-1) T (by rw [p.root]; ring) (by rw [pow_two,p.square_T])
  have zero : (x-1)^2+(x-1)-1 = 0 := by linear_combination p.root
  have one : x^3-2*x = 1 := by linear_combination (x+1)*p.root
  rw [eq,zero,one,zero_smul,one_smul,zero_sub]

end Pair
end FourteenCovers.AxisMatrices

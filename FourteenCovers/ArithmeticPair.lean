import FourteenCovers.ArithmeticResidue
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Real matrix lifts at every level

For X the lifted trace the conic u²+v²=X²−3 parametrizes the second
generator when the first is the standard half turn. Modulo the parameter
the right side is −(x−1)². Two squares representing −1 in the prime
field give a point with one invertible derivative even when B is split.
-/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open AxisMatrices Congruence
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]
variable (D : RingData A B)

theorem lift_unit (surj : Function.Surjective D.red) {a : A} (h : IsUnit (D.red a)) :
    IsUnit a := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := surj v
  exact isUnit_of_mul_isUnit_left (D.isUnit_of_red (a*b) (by rw [map_mul,hv]))

/-- Newton's correction through a nilpotent ideal, keeping the residue fixed. -/
theorem lift_square (surj : Function.Surjective D.red) (u y : A)
    (hu : IsUnit (2 * D.red u)) (he : (D.red u)^2 = D.red y) :
    ∃ w : A, w^2 = y ∧ D.red w = D.red u := by
  have step (n : ℕ) : ∃ w : A, D.red w = D.red u ∧ D.π^(n+1) ∣ w^2-y := by
    induction n with
    | zero =>
      refine ⟨u, rfl, ?_⟩
      rw [pow_one]
      exact (D.ker _).mp (by rw [map_sub,map_pow,he,sub_self])
    | succ n ih =>
      obtain ⟨w, hw, hd⟩ := ih
      have h₂ : IsUnit (2*w) := lift_unit D surj (by rw [map_mul, map_ofNat, hw]; exact hu)
      obtain ⟨z, hz⟩ := h₂.exists_right_inv
      refine ⟨w - (w^2-y)*z, ?_, ?_⟩
      · rw [map_sub, map_mul, map_sub, map_pow, hw, he, sub_self, zero_mul, sub_zero]
      · have e : (w - (w^2-y)*z)^2 - y = ((w^2-y)*z)^2 := by
          linear_combination -(w^2-y) * hz
        rw [e]
        have h : (D.π^(n+1))^2 ∣ ((w^2-y)*z)^2 := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hd _) _
        rw [← pow_mul] at h
        exact (pow_dvd_pow D.π (by omega : n+1+1 ≤ (n+1)*2)).trans h
  obtain ⟨w,hw,hd⟩ := step D.e
  rw [pow_succ, D.nil, zero_mul, zero_dvd_iff, sub_eq_zero] at hd
  exact ⟨w,hd,hw⟩

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]

private theorem minus_one (p : ℕ) [Fact p.Prime] :
    ∃ u v : ZMod p, u ≠ 0 ∧ u^2+v^2 = -1 := by
  obtain ⟨u,v,h⟩ := ZMod.sq_add_sq p (-1)
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro e
      simp [hu,e] at h
    exact ⟨v,u,hv,(add_comm _ _).trans h⟩
  exact ⟨u,v,hu,h⟩

include D in
theorem conic (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    (surj : Function.Surjective D.red) (X : A) (hx : (D.red X)^2 = D.red X+1) :
    ∃ u v : A, u^2+v^2 = X^2-3 := by
  obtain ⟨a,b,ha,h⟩ := minus_one p
  let j := algebraMap (ZMod p) B
  have two : IsUnit (2 : B) := by
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr (D.two p)).map j
  have h₁ : IsUnit (D.red X-1) := by
    have e : (D.red X-1)*D.red X = 1 := by linear_combination hx
    exact isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one)
  obtain ⟨u,hu⟩ := surj ((D.red X-1)*j a)
  obtain ⟨v,hv⟩ := surj ((D.red X-1)*j b)
  have h₂ : IsUnit (2 * D.red u) := by
    rw [hu]
    exact two.mul (h₁.mul ((isUnit_iff_ne_zero.mpr ha).map j))
  have he : (D.red u)^2 = D.red (X^2-3-v^2) := by
    have e := congrArg j h
    rw [map_add, map_pow, map_pow, map_neg, map_one] at e
    rw [map_sub, map_sub, map_pow, map_ofNat, map_pow, hu, hv]
    linear_combination (D.red X-1)^2 * e - 2*hx
  obtain ⟨w,hw,_⟩ := lift_square D surj u _ h₂ he
  exact ⟨w,v,by rw [hw,sub_add_cancel]⟩

/-- A pair of matrices over the given coefficient ring. -/
structure TracePair (X : A) where
  R : Mat A
  T : Mat A
  detR : R.det = 1
  detT : T.det = 1
  trR : R.trace = 0
  trT : T.trace = X
  trRT : (R*T).trace = -1

private theorem conic_det (X u v δ : A) (h : u^2+v^2 = X^2-3) (hd : 2*δ = 1) :
    let a := δ*(X+u)
    let b := δ*(1+v)
    a*(X-a)-b*(b-1) = 1 := by
  let a := δ*(X+u)
  let b := δ*(1+v)
  have hu : u = 2*a-X := by unfold a; linear_combination -(X+u)*hd
  have hv : v = 2*b-1 := by unfold b; linear_combination -(1+v)*hd
  rw [hu,hv] at h
  change a*(X-a)-b*(b-1) = 1
  have h₄ : 4*(a*(X-a)-b*(b-1)) = 4*1 := by linear_combination -h
  have he : (4 : A)*δ^2 = 1 := by linear_combination (2*δ+1)*hd
  exact (isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one)).mul_left_cancel h₄

def fromConic (X u v δ : A) (h : u^2+v^2 = X^2-3) (hd : 2*δ = 1) :
    TracePair X where
  R := !![0,1;-1,0]
  T := !![δ*(X+u),δ*(1+v);δ*(1+v)-1,X-δ*(X+u)]
  detR := by simp [Matrix.det_fin_two]
  detT := by simpa [Matrix.det_fin_two] using conic_det X u v δ h hd
  trR := by simp [Matrix.trace_fin_two]
  trT := by simp [Matrix.trace_fin_two]
  trRT := by simp [Matrix.trace_fin_two]; ring

def pairOfGolden (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    (surj : Function.Surjective D.red) (X : A) (hx : (D.red X)^2 = D.red X+1) :
    TracePair X := by
  classical
  have two : IsUnit (2 : A) := by
    apply lift_unit D surj
    simpa [map_ofNat] using (isUnit_iff_ne_zero.mpr (D.two p)).map (algebraMap (ZMod p) B)
  let ex := conic D p surj X hx
  let y := two.exists_right_inv
  exact fromConic X ex.choose ex.choose_spec.choose y.choose ex.choose_spec.choose_spec y.choose_spec


abbrev Letters := FreeGroup Bool

def r : Letters := FreeGroup.of true
def t : Letters := FreeGroup.of false

theorem generate : Subgroup.closure {r,t} = ⊤ := by
  have eq : Set.range (FreeGroup.of (α := Bool)) = {r,t} := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp [r,t]
    · rintro (h|h)
      · exact ⟨true,h.symm⟩
      · exact ⟨false,(show x = t from h).symm⟩
  rw [← eq, FreeGroup.closure_range_of]

namespace TracePair
variable {X : A} (F : TracePair X)

def toSL : Letters →* Matrix.SpecialLinearGroup (Fin 2) A :=
  FreeGroup.lift fun b => if b then ⟨F.R,F.detR⟩ else ⟨F.T,F.detT⟩

def rep : Letters →* Mat A where
  toFun g := (F.toSL g).val
  map_mul' a b := by rw [map_mul]; rfl
  map_one' := by rw [map_one]; rfl

theorem det (g : Letters) : (F.rep g).det = 1 := (F.toSL g).property

theorem rep_r : F.rep r = F.R := by
  change (F.toSL _).val = _
  rw [toSL,r,FreeGroup.lift_apply_of]
  rfl

theorem rep_t : F.rep t = F.T := by
  change (F.toSL _).val = _
  rw [toSL,t,FreeGroup.lift_apply_of]
  rfl

abbrev image := Letters ⧸ signKernel F.rep

def realization : Realization Letters F.image A := projective F.rep F.det

theorem sign : F.realization.q (r^2) = 1 := by
  apply (projective_sign F.rep F.det _).mpr
  right
  rw [map_pow,F.rep_r,sq,square_of_det_one F.detR,F.trR,zero_smul,zero_sub]

def generators {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]
    (param : D.π = (X^2-2)^2 + (X^2-2) - 1) (gold : (D.red X)^2 = D.red X+1)
    (expand : ∀ y : B, ∃ a b : ZMod p,
      y = algebraMap (ZMod p) B a + D.red X * algebraMap (ZMod p) B b)
    (rank : Module.finrank (ZMod p) B = 2) :
    Generators D F.realization p where
  r := r
  t := t
  trace_r := by change (F.rep _).trace = _; rw [F.rep_r,F.trR]
  trace_rt := by change (F.rep _ * F.rep _).trace = _; rw [F.rep_r,F.rep_t,F.trRT]
  parameter := by
    change D.π = ((F.rep t).trace^2-2)^2 + ((F.rep t).trace^2-2) - 1
    rw [F.rep_t, F.trT, param]
  golden := by
    change (D.red (F.rep t).trace)^2 = D.red (F.rep t).trace + 1
    rw [F.rep_t, F.trT, gold]
  expand := by
    change ∀ y : B, ∃ a b : ZMod p,
      y = algebraMap (ZMod p) B a + D.red (F.rep t).trace * algebraMap (ZMod p) B b
    rw [F.rep_t,F.trT]
    exact expand
  rank := rank

end TracePair

variable {n : ℕ}

theorem data_surj (hp : 5 < p) (hn : 2 ≤ n) : Function.Surjective (data hp hn).red := by
  intro b
  obtain ⟨a,ha⟩ := residue_surjective hp b
  exact ⟨truncate p n a, (data_red hp hn a).trans ha⟩

def pair (hp : 5 < p) (hn : 2 ≤ n) : TracePair (truncate p n (realTrace p)) :=
  pairOfGolden (data hp hn) p (data_surj hp hn) _
    (by rw [data_trace]; exact root_eq _)

def generators (hp : 5 < p) (hn : 2 ≤ n) :
    Generators (data hp hn) (pair hp hn).realization p :=
  (pair hp hn).generators (data hp hn) (data_parameter hp hn)
    (by rw [data_trace]; exact root_eq _)
    (by rw [data_trace]; exact residue_expand p)
    (QuadraticAlgebra.finrank_eq_two 1 1)

theorem generated (hp : 5 < p) (hn : 2 ≤ n) : (generators hp hn).Generated :=
  (generators hp hn).generated generate

/-- At every positive depth the full scalar quotient and the common
sign quotient have the same kernel and order. -/
theorem projective_order (hp : 5 < p) (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i) (h : i ≤ n) :
    let F := pair hp hn
    let f := shorter p h
    (F.realization.pgl f).ker = signKernel (f.mapMatrix.toMonoidHom.comp F.rep) ∧
    Nat.card (F.realization.pgl f).range = 60 * p^(6*(i-1)) :=
  projective_levels (data hp hn) (shorter p h) (pair hp hn).rep (pair hp hn).det
    (generators hp hn) generate hi h (shorter_kernel hp hn h)

theorem order (hp : 5 < p) (hn : 2 ≤ n) :
    Nat.card (pair hp hn).image = 60 * p^(6*(n-1)) :=
  (generators hp hn).group_card (pair hp hn).sign (generated hp hn)

theorem orders (hp : 5 < p) (hn : 2 ≤ n) :
    let g := (pair hp hn).realization.pgl (shorter p hn)
    orderOf (g r) = 2 ∧ orderOf (g (r*t)) = 3 ∧ orderOf (g t) = 5*p :=
  (generators hp hn).pgl_orders (shorter p hn) (pair hp hn).sign (generated hp hn)
    (shorter_kernel hp hn hn)

end
end FourteenCovers.CyclotomicSquare.Arithmetic

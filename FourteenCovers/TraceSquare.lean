import FourteenCovers.Congruence
import FourteenCovers.ProjectiveImage

/-!
## The square of the arithmetic parameter

Work directly with the trace X of the given fifth-turn lift. At length
two the error g = X² − X − 1 has square zero. Its first-order correction
(2X−1)g/5 is a generator of the same ideal. This identifies the marking
of the matrix image with the sixty flags and their voltage coordinates.
-/
namespace FourteenCovers.Congruence.Generators
open AxisMatrices FlagTable Module
noncomputable section

variable {A B L G : Type*} [CommRing A] [CommRing B] [Group L] [Group G]
  {D : RingData A B} {S : Realization L G A}
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] (T : Generators D S p)

def X := (S.M T.t).trace
def error := T.X^2 - T.X - 1

theorem factor : D.π = T.error * (T.X^2 + T.X - 1) := by
  rw [T.parameter]
  unfold error X
  ring

theorem error_square (depth : D.e = 2) : T.error^2 = 0 := by
  obtain ⟨z,hz⟩ := (D.ker T.error).mp (by
    simp only [error,map_sub,map_pow,map_one,show D.red T.X ^ 2 = D.red T.X + 1 from T.golden]
    ring)
  rw [hz,mul_pow,← depth,D.nil,zero_mul]

theorem residue_coordinates (a b : ℤ)
    (h : (a : B) + b * D.red T.X = 0) : (a : ZMod p) = 0 ∧ (b : ZMod p) = 0 := by
  haveI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  let v : Fin 2 → B := ![1,D.red T.X]
  have span : ⊤ ≤ Submodule.span (ZMod p) (Set.range v) := by
    intro y _
    obtain ⟨s,t,rfl⟩ := T.expand y
    have e : algebraMap (ZMod p) B s + D.red (S.M T.t).trace * algebraMap (ZMod p) B t =
        s • v 0 + t • v 1 := by simp [v,X,Algebra.smul_def,mul_comm]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
  let C := basisOfTopLeSpanOfCardEqFinrank v span (by simp [T.rank])
  have cv (i : Fin 2) : C i = v i := by simp [C,coe_basisOfTopLeSpanOfCardEqFinrank]
  have q : (a : ZMod p) • C 0 + (b : ZMod p) • C 1 = 0 := by
    simpa [cv,v,Algebra.smul_def] using h
  have f := congrArg C.repr q
  exact ⟨by simpa using congrArg (fun z => z (0 : Fin 2)) f,
         by simpa using congrArg (fun z => z (1 : Fin 2)) f⟩


variable [Algebra (ZMod p) A]

def fifth : A := algebraMap (ZMod p) A (5 : ZMod p)⁻¹

theorem fifth_mul (hp : 5 < p) : 5 * (fifth (p := p) : A) = 1 := by
  simpa [fifth,map_ofNat] using congrArg (algebraMap (ZMod p) A)
    (mul_inv_cancel₀ (Voltage.five_ne_zero hp))

def correction := (2*T.X-1) * T.error * fifth (p := p)

theorem correction_square (depth : D.e = 2) : T.correction^2 = 0 := by
  rw [correction,mul_pow,mul_pow,T.error_square depth,mul_zero,zero_mul]

theorem correction_mul (hp : 5 < p) (depth : D.e = 2) :
    (2*T.X-1)*T.correction = T.error := by
  rw [correction,← mul_assoc,← mul_assoc,← pow_two,
    show (2*T.X-1)^2 = 5+4*T.error by unfold error; ring]
  linear_combination 4 * (fifth (p := p) : A) * T.error_square depth +
    T.error * fifth_mul (A := A) hp

theorem red_correction : D.red T.correction = 0 := by
  have he : D.red T.error = 0 := by
    simp only [error,map_sub,map_pow,map_one,show D.red T.X ^ 2 = D.red T.X + 1 from T.golden]
    ring
  rw [correction,map_mul,map_mul,he,mul_zero,zero_mul]

def adjusted (hp : 5 < p) (depth : D.e = 2) : Matrices A where
  R := S.M T.r
  T := S.M T.t
  x := T.X - T.correction
  e := T.correction
  golden := by
    have hc := T.correction_mul hp depth
    unfold error at hc
    linear_combination T.correction_square depth - hc
  square := T.correction_square depth
  detR := S.det _
  detT := S.det _
  trR := T.trace_r
  trT := (sub_add_cancel T.X T.correction).symm
  trRT := T.trace_rt

theorem separated (hp : 5 < p) (depth : D.e = 2) :
    (T.adjusted hp depth).Separated p := by
  intro a b c d h
  simp only [adjusted] at h
  have hab := congrArg D.red h
  simp only [map_add,map_intCast,map_mul,map_sub,T.red_correction,sub_zero,zero_mul,
    add_zero,map_zero] at hab
  obtain ⟨ha,hb⟩ := T.residue_coordinates _ _ hab
  refine ⟨ha,hb,?_⟩
  have a0 : (a : A) = 0 := by simpa using congrArg (algebraMap (ZMod p) A) ha
  have b0 : (b : A) = 0 := by simpa using congrArg (algebraMap (ZMod p) A) hb
  rw [a0,b0,zero_mul,zero_add,zero_add] at h
  have e : D.red ((c : A) + d * (T.X - T.correction)) = 0 := by
    apply D.cancel (i := 1) (by omega)
    rw [pow_one,T.factor,← T.correction_mul hp depth,
      mul_right_comm (2*T.X-1),mul_assoc,mul_assoc,h,mul_zero,mul_zero]
  rw [map_add,map_intCast,map_mul,map_intCast,map_sub,T.red_correction,sub_zero] at e
  exact T.residue_coordinates _ _ e

/-- Evaluate the actual generators, without any change of basis or
choice of eigenvalue. -/
def letters : Word → L
  | [] => 1
  | b::w => (if b then T.r else T.t) * letters w

theorem word_matrix (hp : 5 < p) (depth : D.e = 2) (w : Word) :
    (T.adjusted hp depth).word w = S.M (T.letters w) := by
  induction w with
  | nil => simp [Matrices.word,letters]
  | cons b w ih =>
    rw [Matrices.word,letters,map_mul,ih]
    cases b <;> rfl

theorem square_kernel (hp : 5 < p) (depth : D.e = 2) (w : Word) :
    perm p w = 1 ↔ ∃ k : A, S.M (T.letters w) = k • (1 : Mat A) := by
  rw [← T.word_matrix hp depth]
  exact ((T.adjusted hp depth).scalar_iff hp (T.separated hp depth) w).symm

theorem square_realization (hp : 5 < p) (depth : D.e = 2) :
    Voltage.Passport p ∧ Nat.card (T.adjusted hp depth).image = 60 * p^6 ∧
    ∃ f : Voltage.monodromy p ≃* (T.adjusted hp depth).image, ∀ w : Word,
      (f ⟨perm p w,perm_mem p w⟩).val = (T.adjusted hp depth).project w :=
  ⟨Voltage.family hp, (T.adjusted hp depth).image_card hp (T.separated hp depth),
    (T.adjusted hp depth).iso hp (T.separated hp depth),
    (T.adjusted hp depth).iso_word hp (T.separated hp depth)⟩

end
end FourteenCovers.Congruence.Generators

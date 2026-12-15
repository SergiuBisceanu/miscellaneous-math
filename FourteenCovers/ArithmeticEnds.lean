import FourteenCovers.ArithmeticLinear

/-! The two permutations of signed endpoints read from conjugation on
the translation subgroup. The pole is the fifth power of the lifted turn. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting FirstLayer FlagTable Coset Square
noncomputable section

def motion (b : Bool) : Axis → EndPoint :=
  if b then ![(1,false),(0,false),(5,false),(3,true),(4,true),(2,false)]
  else ![(0,false),(2,false),(3,false),(4,false),(5,false),(1,false)]

def advance (b : Bool) (x : EndPoint) : EndPoint :=
  if x.2 then reverseEnd (motion b x.1) else motion b x.1

def itinerary : Word → EndPoint → EndPoint
  | [], x => x
  | b::w, x => advance b (itinerary w x)

def visit : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else decide (n % 2 = 0) :: visit k (n/2)

def route (x : EndPoint) : Word :=
  visit 9 (if x.2 then ![366,183,182,22,45,91] x.1 else ![1,2,5,11,23,10] x.1)

theorem reachable : ∀ x : EndPoint, itinerary (route x) (0,false) = x := by decide +kernel

def signedWeight (x : EndPoint) (j : Voltage.Flag) : ℤ :=
  if x.2 then -Voltage.weight x.1 j else Voltage.weight x.1 j

set_option maxHeartbeats 6000000 in
theorem motion_weight : ∀ (b : Bool) (i : Axis) (j : Voltage.Flag),
    signedWeight (motion b i) ((step b).go j) = Voltage.weight i j := by decide +kernel

def endpointShift (p : ℕ) (x : EndPoint) :=
  Voltage.translation (if x.2 then - coordinate p x.1 else coordinate p x.1)

theorem endpointShift_apply (p : ℕ) (x : EndPoint) (j : Voltage.Flag) (z : ZMod p) :
    endpointShift p x (j,z) = (j,z+5*(signedWeight x j : ZMod p)) := by
  rcases x with ⟨i,_|_⟩ <;>
    simp [endpointShift,signedWeight,Voltage.translation,coordinate,ite_mul,Finset.sum_neg_distrib]

def letterPerm (p : ℕ) (b : Bool) := if b then Voltage.R p else Voltage.T p

theorem letterPerm_apply (p : ℕ) (b : Bool) (j : Voltage.Flag) (z : ZMod p) :
    letterPerm p b (j,z) = ((step b).go j,z + ((step b).add j : ZMod p)) := by
  cases b <;> rfl

theorem conjugate_shift (p : ℕ) (b : Bool) (i : Axis) :
    letterPerm p b * shift p i * (letterPerm p b)⁻¹ = endpointShift p (motion b i) := by
  apply mul_right_cancel (b := letterPerm p b)
  rw [inv_mul_cancel_right]
  apply Equiv.ext
  rintro ⟨j,z⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_apply, letterPerm_apply,
    letterPerm_apply, endpointShift_apply, motion_weight, add_right_comm]

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

attribute [local instance] Coset.rotation_normal

def vector (x : EndPoint) : V (GoldenSquare.B p) :=
  if x.2 then -(axes hp hn).v x.1 else (axes hp hn).v x.1

theorem vector_neg (x : EndPoint) : vector hp hn (reverseEnd x) = -vector hp hn x := by
  rcases x with ⟨i,_|_⟩ <;> simp [vector,reverseEnd]

theorem vector_injective : Function.Injective (vector hp hn) := by
  let v := (axes hp hn).v
  have two : (1 : ZMod p) ≠ -1 := by
    intro h
    exact two_ne hp (by simpa [one_add_one_eq_two] using (neg_eq_iff_add_eq_zero.mp h.symm))
  have distinct (i j : Axis) : v i ≠ -v j := by
    intro h
    have e := congrArg (fun y => v.repr y i) h
    simp only [map_neg,Finsupp.neg_apply,Module.Basis.repr_self_apply,if_true] at e
    by_cases hji : j = i
    · exact two (by simpa [hji] using e)
    · simp [hji] at e
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  · exact Prod.ext (v.injective h) rfl
  · exact (distinct i j h).elim
  · exact (distinct j i h.symm).elim
  · exact Prod.ext (v.injective (neg_injective h)) rfl

def encode (y : V (GoldenSquare.B p)) :=
  Voltage.translation ((5 : ZMod p) • (axes hp hn).v.equivFun y)

theorem encode_injective : Function.Injective (encode hp hn) := by
  intro u v h
  exact (axes hp hn).v.equivFun.injective
    (smul_right_injective _ (Voltage.five_ne_zero hp) (Voltage.translation_injective h))

theorem encode_vector (x : EndPoint) :
    encode hp hn (vector hp hn x) = endpointShift p x := by
  have e (i : Axis) : (5 : ZMod p) • (axes hp hn).v.equivFun ((axes hp hn).v i) =
      coordinate p i := by
    funext j
    rw [Pi.smul_apply,Module.Basis.equivFun_self,coordinate,smul_eq_mul]
    by_cases h : i = j <;> simp [h,eq_comm]
  rcases x with ⟨i,_|_⟩ <;> simp only [encode,vector,endpointShift,Bool.false_eq_true,if_false,if_true,map_neg,smul_neg,e]

theorem act_axis (b : Bool) (i : Axis) :
    ad hp hn (project hp hn (marked hp hn (FreeGroup.of b))) ((axes hp hn).v i) =
      vector hp hn (motion b i) := by
  obtain ⟨g,hg,hc,he⟩ := sheets_axis hp hn i
  have hb : sheets hp hn (marked hp hn (FreeGroup.of b)) = letterPerm p b := by
    cases b
    · exact sheets_t hp hn
    · exact sheets_r hp hn
  apply encode_injective hp hn
  rw [← hc,ad_coeff hp hn _ _ hg,encode_vector]
  exact (sheets_translation hp hn ((rotation_normal hp hn).conj_mem _ hg _)).symm.trans (by
    rw [map_mul,map_mul,map_inv,he,hb,conjugate_shift])

theorem act_vector (b : Bool) (x : EndPoint) :
    ad hp hn (project hp hn (marked hp hn (FreeGroup.of b))) (vector hp hn x) =
      vector hp hn (advance b x) := by
  rcases x with ⟨i,_|_⟩
  · exact act_axis hp hn b i
  · change ad hp hn (project hp hn (marked hp hn (FreeGroup.of b))) (-(axes hp hn).v i) =
      vector hp hn (reverseEnd (motion b i))
    rw [map_neg,act_axis,vector_neg]

theorem act_word (w : Word) (x : EndPoint) :
    ad hp hn (project hp hn (marked hp hn (letters w))) (vector hp hn x) =
      vector hp hn (itinerary w x) := by
  induction w with
  | nil =>
    rw [show letters [] = 1 from rfl,map_one,map_one,map_one,Module.End.one_apply]
    rfl
  | cons b w ih =>
    have e : letters (b::w) = FreeGroup.of b * letters w := by cases b <;> rfl
    rw [e,map_mul,map_mul,map_mul,Module.End.mul_apply,ih,act_vector,itinerary]

end
end FourteenCovers.CyclotomicSquare.Arithmetic

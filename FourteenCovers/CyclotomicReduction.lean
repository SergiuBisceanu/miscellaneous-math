import FourteenCovers.CyclotomicIdeal
import FourteenCovers.CyclotomicModel

/-! Exact kernel in the integral cyclotomic algebra, followed by
reduction of the two generating matrices in the eigenvalue basis. -/
namespace FourteenCovers.CyclotomicSquare
open GoldenSquare FlagTable AxisMatrices
open Polynomial (aeval cyclotomic)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def reduction (hp : 5 < p) : Ring p →ₐ[ℤ] Split p :=
  AdjoinRoot.liftHom _ (y p) (y_root hp)

theorem reduction_z (hp : 5 < p) : reduction hp (z p) = y p :=
  AdjoinRoot.liftHom_root _ _

omit [Fact p.Prime] in
theorem tenth_map {C : Type*} [CommRing C] (f : Ring p →+* C) :
    f (aeval (z p) (cyclotomic 10 ℤ)) = aeval (f (z p)) (cyclotomic 10 ℤ) := by
  simp only [tenth,map_add,map_sub,map_pow,Polynomial.aeval_X,map_one]

theorem kills_square (hp : 5 < p) :
    (m p)^2 ≤ RingHom.ker (reduction hp).toRingHom := by
  have hp0 : reduction hp (p : Ring p) = 0 := by
    rw [map_natCast]
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod p) (Split p)) (ZMod.natCast_self p)
  have he : reduction hp (aeval (z p) (cyclotomic 10 ℤ)) ^ 2 = 0 := by
    change (reduction hp).toRingHom _ ^ 2 = 0
    rw [tenth_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,reduction_z,y_square]
  rw [sq,m,Ideal.span_pair_mul_span_pair,Ideal.span_le]
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rw [SetLike.mem_coe,RingHom.mem_ker]
  change reduction hp a = 0
  rcases ha with rfl | rfl | rfl | rfl <;> rw [map_mul] <;>
    first | rw [hp0,zero_mul] | rw [hp0,mul_zero] | rw [← sq,he]

abbrev AtSquare (p : ℕ) := Ring p ⧸ (m p)^2

def reduce (p : ℕ) : Ring p →+* AtSquare p := Ideal.Quotient.mk _

theorem return_map (hp : 5 < p) :
    ∃ f : Split p →+* AtSquare p, f (y p) = reduce p (z p) := by
  have h0 : (p : AtSquare p) = 0 := by
    rw [← map_natCast (reduce p)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (p_mem hp)
  let i := ZMod.castHom (ringChar.dvd h0) (AtSquare p)
  obtain ⟨v,hv⟩ := (primitive (p := p)).isUnit (by omega) |>.exists_right_inv
  apply interpolate hp i (v := reduce p v)
  · rw [← map_mul,hv,map_one]
  rw [← tenth_map,← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [sq,sq]
  exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

theorem reduction_kernel (hp : 5 < p) :
    RingHom.ker (reduction hp).toRingHom = (m p)^2 := by
  refine le_antisymm ?_ (kills_square hp)
  obtain ⟨f,hf⟩ := return_map hp
  have eq : f.comp (reduction hp).toRingHom = reduce p := by
    apply RingHom.toIntAlgHom_injective
    apply AdjoinRoot.algHom_ext
    change f (reduction hp (z p)) = reduce p (z p)
    rw [reduction_z,hf]
  intro a ha
  change reduction hp a = 0 at ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change reduce p a = 0
  rw [← eq,RingHom.comp_apply]
  exact (congrArg f ha).trans (map_zero f)

theorem radical_kernel (hp : 5 < p) :
    RingHom.ker (reduction hp).toRingHom = (prime p).radical ^ 2 := by
  rw [radical hp,reduction_kernel hp]

def inverseRoot (p : ℕ) := z p ^ (10*p-1)

theorem root_inverse (p : ℕ) [Fact p.Prime] : z p * inverseRoot p = 1 := by
  rw [inverseRoot,← pow_succ',Nat.sub_add_cancel (by have := (Fact.out : p.Prime).pos; omega)]
  exact primitive.pow_eq_one

set_option maxHeartbeats 1000000 in
theorem trace_reduction (hp : 5 < p) :
    reduction hp (z p + inverseRoot p) = x p + e p := by
  have inv : y p * reduction hp (inverseRoot p) = 1 := by
    rw [← reduction_z hp,← map_mul,root_inverse,map_one]
  have hu : IsUnit (y p) := ⟨⟨_,_,eigen p,(mul_comm _ _).trans (eigen p)⟩,rfl⟩
  have eq : reduction hp (inverseRoot p) = x p + e p - y p :=
    hu.mul_left_cancel (inv.trans (eigen p).symm)
  rw [map_add,reduction_z,eq,add_sub_cancel]

/-- A determinant-one pair in the cyclotomic integer ring. -/
structure Lifts (p : ℕ) where
  R : Mat (Ring p)
  T : Mat (Ring p)
  detR : R.det = 1
  detT : T.det = 1
  trR : R.trace = 0
  trT : T.trace = z p + inverseRoot p
  trRT : (R*T).trace = -1

def standard (p : ℕ) [Fact p.Prime] : Lifts p where
  R := !![0,1;-1,0]
  T := !![z p,1;0,inverseRoot p]
  detR := by simp [Matrix.det_fin_two]
  detT := by simp [Matrix.det_fin_two,root_inverse]
  trR := by simp [Matrix.trace_fin_two]
  trT := by simp [Matrix.trace_fin_two]
  trRT := by simp [Matrix.trace_fin_two]

namespace Lifts
variable (L : Lifts p)

def word : Word → Mat (Ring p)
  | [] => 1
  | b::w => (if b then L.R else L.T) * word w

def model (hp : 5 < p) : Matrices (Split p) where
  R := (reduction hp).toRingHom.mapMatrix L.R
  T := (reduction hp).toRingHom.mapMatrix L.T
  x := x p
  e := e p
  golden := golden p
  square := nilpotent p
  detR := by rw [← RingHom.map_det,L.detR,map_one]
  detT := by rw [← RingHom.map_det,L.detT,map_one]
  trR := by
    have h := congrArg (reduction hp) L.trR
    simpa [Matrix.trace_fin_two] using h
  trT := by
    have h := (congrArg (reduction hp) L.trT).trans (trace_reduction hp)
    simpa [Matrix.trace_fin_two] using h
  trRT := by
    rw [← map_mul]
    have h := congrArg (reduction hp) L.trRT
    simpa [Matrix.trace_fin_two] using h

theorem word_map (hp : 5 < p) (w : Word) :
    (reduction hp).toRingHom.mapMatrix (L.word w) = (L.model hp).word w := by
  induction w with
  | nil => rw [word,map_one,Matrices.word]
  | cons b w ih =>
    rw [word,map_mul,ih,Matrices.word]
    cases b <;> rfl

/-- Entrywise congruence, with no chosen prime of the splitting field. -/
def congruent (M N : Mat (Ring p)) : Prop :=
  ∀ i j, (M-N) i j ∈ (prime p).radical^2

theorem congruent_iff (hp : 5 < p) (M N : Mat (Ring p)) :
    congruent M N ↔ (reduction hp).toRingHom.mapMatrix M =
      (reduction hp).toRingHom.mapMatrix N := by
  unfold congruent
  rw [← radical_kernel hp]
  simp only [Matrix.sub_apply,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact ⟨fun h => Matrix.ext h,fun h i j => congrArg (fun M => M i j) h⟩

set_option maxHeartbeats 1000000 in
/-- The projective relation test for the original integral word. -/
theorem square_scalar (hp : 5 < p) (w : Word) :
    (∃ k : Ring p, congruent (L.word w) (k • 1)) ↔ perm p w = 1 := by
  have sep : (L.model hp).Separated p := separated p
  constructor
  · rintro ⟨k,hk⟩
    rw [congruent_iff hp,L.word_map] at hk
    apply ((L.model hp).scalar_iff hp sep w).mp
    refine ⟨reduction hp k, hk.trans ?_⟩
    have e (k : Ring p) (M : Mat (Ring p)) :
        (reduction hp).toRingHom.mapMatrix (k • M) =
        reduction hp k • (reduction hp).toRingHom.mapMatrix M :=
      Matrix.ext fun i j => map_mul (reduction hp) k (M i j)
    rw [e,map_one]
  · intro h
    rcases ((L.model hp).kernel hp sep w).mp h with h | h
    · exact ⟨1,by rw [one_smul,congruent_iff hp,L.word_map,h,map_one]⟩
    exact ⟨-1,by rw [neg_smul,one_smul,congruent_iff hp,L.word_map,h,map_neg,map_one]⟩

theorem square_sign (hp : 5 < p) (w : Word) :
    perm p w = 1 ↔ congruent (L.word w) 1 ∨ congruent (L.word w) (-1) := by
  rw [congruent_iff hp,congruent_iff hp,L.word_map,map_one,map_neg,map_one]
  exact (L.model hp).kernel hp (separated p) w

set_option maxHeartbeats 1200000 in
theorem realization (hp : 5 < p) :
    Voltage.Passport p ∧ Nat.card (L.model hp).image = 60 * p^6 ∧
    ∃ f : Voltage.monodromy p ≃* (L.model hp).image, ∀ w : Word,
      (f ⟨perm p w,perm_mem p w⟩).val = (L.model hp).project w :=
  ⟨Voltage.family hp, (L.model hp).image_card hp (separated p),
    (L.model hp).iso hp (separated p), (L.model hp).iso_word hp (separated p)⟩

end Lifts
end
end FourteenCovers.CyclotomicSquare

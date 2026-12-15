import FourteenCovers.MatrixLayer
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Finiteness

/-!
# Congruence coefficients for determinant-one lifts

The residue ring may be a product. In the projective case all signs are
simultaneous across the factors. A lift reducing to the identity fixes
the sign uniquely. Reduction modulo the parameter then makes division by
its powers unambiguous in every nonzero layer.
-/

namespace FourteenCovers.Congruence

open AxisMatrices Lifting MatrixLayer
noncomputable section

/-- Only the top annihilator needs to be tested. The lower annihilators
are contained in it by multiplication by a further power. -/
structure RingData (A B : Type*) [CommRing A] [CommRing B] where
  π : A
  e : ℕ
  length : 2 ≤ e
  red : A →+* B
  nil : π ^ e = 0
  ker : ∀ a, red a = 0 ↔ ∃ z, a = π * z
  ann : ∀ a, π ^ (e-1) * a = 0 → red a = 0
  odd : (2 : B) ≠ 0

/-- A matrix group or its image modulo the common sign. The lift group
can also be an abstract group represented by determinant-one matrices. -/
structure Realization (L G A : Type*) [Group L] [Group G] [CommRing A] where
  M : L →* Mat A
  det : ∀ a, (M a).det = 1
  q : L →* G
  onto : Function.Surjective q
  trivial : ∀ a, M a = 1 → q a = 1
  signs : ∀ a, q a = 1 → M a = 1 ∨ M a = -1

variable {A B L G : Type*} [CommRing A] [CommRing B] [Group L] [Group G]
  (D : RingData A B) (S : Realization L G A)

namespace RingData

theorem cancel {i : ℕ} (hi : i < D.e) {a : A} (h : D.π ^ i * a = 0) : D.red a = 0 := by
  apply D.ann
  rw [show D.e - 1 = D.e - 1 - i + i by omega, pow_add, mul_assoc, h, mul_zero]

theorem red_π : D.red D.π = 0 := (D.ker _).2 ⟨1, (mul_one _).symm⟩

theorem red_pow {i : ℕ} (hi : 1 ≤ i) : D.red (D.π ^ i) = 0 := by
  rw [map_pow, D.red_π, zero_pow (by omega : i ≠ 0)]

theorem red_smul (c : A) (X : Mat A) :
    D.red.mapMatrix (c • X) = D.red c • D.red.mapMatrix X := by
  ext j k
  exact map_mul D.red c (X j k)

theorem reduce {i : ℕ} (hi : 1 ≤ i) {N X : Mat A} (h : N = 1 + D.π ^ i • X) :
    D.red.mapMatrix N = 1 := by
  rw [h, map_add, map_one, D.red_smul, D.red_pow hi, zero_smul, add_zero]

theorem red_eq {i : ℕ} (hi : i < D.e) {X Y : Mat A}
    (h : D.π ^ i • X = D.π ^ i • Y) : D.red.mapMatrix X = D.red.mapMatrix Y := by
  ext j k
  change D.red (X j k) = D.red (Y j k)
  rw [← sub_eq_zero, ← map_sub]
  apply D.cancel hi
  rw [mul_sub, sub_eq_zero]
  exact congrArg (fun Z : Mat A => Z j k) h

theorem red_zero (X : Mat A) :
    D.red.mapMatrix X = 0 ↔ ∃ Y : Mat A, X = D.π • Y := by
  constructor
  · intro h
    have hz (j k : Fin 2) : ∃ z, X j k = D.π * z :=
      (D.ker _).1 (congrArg (fun Z : Mat B => Z j k) h)
    choose y hy using hz
    exact ⟨Matrix.of y, Matrix.ext fun j k => hy j k⟩
  · rintro ⟨Y, rfl⟩
    rw [D.red_smul, D.red_π, zero_smul]

include D in
theorem no_sign : (1 : Mat B) ≠ -1 := by
  intro h
  have e : (1 : B) = -1 := by simpa using congrArg (fun Z : Mat B => Z 0 0) h
  exact D.odd (by simpa [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp e.symm)

theorem det_expand (c : A) (X : Mat A) :
    (1 + c • X).det = 1 + c * (X.trace + c * X.det) := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem trace_zero {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {N X : Mat A}
    (h : N = 1 + D.π ^ i • X) (hd : N.det = 1) : (D.red.mapMatrix X).trace = 0 := by
  rw [h, det_expand, add_eq_left] at hd
  have hz := D.cancel he hd
  rw [map_add, map_mul, D.red_pow hi, zero_mul, add_zero, Matrix.trace_fin_two, map_add] at hz
  rw [Matrix.trace_fin_two]
  exact hz

end RingData

namespace Realization

theorem inverse (a : L) : S.M (a⁻¹) * S.M a = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem inverse' (a : L) : S.M a * S.M (a⁻¹) = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem eq_or_neg {a b : L} (h : S.q a = S.q b) :
    S.M a = S.M b ∨ S.M a = -S.M b := by
  have eq : S.M (a * b⁻¹) * S.M b = S.M a := by
    rw [← map_mul, inv_mul_cancel_right]
  have hk : S.q (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases S.signs _ hk with hs | hs
  · left
    rwa [hs, one_mul, eq_comm] at eq
  · right
    rwa [hs, neg_mul, one_mul, eq_comm] at eq

theorem residue_inv (a : L) :
    D.red.mapMatrix (S.M (a⁻¹)) = (D.red.mapMatrix (S.M a)).adjugate := by
  have h : D.red.mapMatrix (S.M a) * (D.red.mapMatrix (S.M a)).adjugate = 1 := by
    rw [Matrix.mul_adjugate, ← RingHom.map_det, S.det, map_one, one_smul]
  calc
    _ = D.red.mapMatrix (S.M (a⁻¹)) *
        (D.red.mapMatrix (S.M a) * (D.red.mapMatrix (S.M a)).adjugate) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, ← map_mul, S.inverse, map_one, one_mul]

end Realization

/-- An expansion of the lift at level i. -/
def Expands (i : ℕ) (a : L) (X : Mat A) : Prop := S.M a = 1 + D.π ^ i • X

namespace Expands

variable {D S} {i : ℕ} {a b : L} {X Y : Mat A}

theorem reduce (h : Expands D S i a X) (hi : 1 ≤ i) : D.red.mapMatrix (S.M a) = 1 :=
  D.reduce hi h

theorem unique (ha : Expands D S i a X) (hb : Expands D S i b Y)
    (hi : 1 ≤ i) (he : i < D.e) (h : S.q a = S.q b) :
    D.red.mapMatrix X = D.red.mapMatrix Y := by
  rcases S.eq_or_neg h with hs | hs
  · exact D.red_eq he (add_left_cancel (ha.symm.trans (hs.trans hb)))
  · have hh := congrArg D.red.mapMatrix hs
    rw [ha.reduce hi, map_neg, hb.reduce hi] at hh
    exact (D.no_sign hh).elim

theorem mul (ha : Expands D S i a X) (hb : Expands D S i b Y) :
    Expands D S i (a * b) (X + S.M a * Y) := by
  unfold Expands at *
  rw [map_mul, hb, mul_add, mul_one, mul_smul_comm, smul_add, ← add_assoc, ← ha]

theorem inv (ha : Expands D S i a X) : Expands D S i (a⁻¹) (-(S.M (a⁻¹) * X)) := by
  have h := S.inverse a
  unfold Expands at *
  rw [ha, mul_add, mul_one, mul_smul_comm] at h
  rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact h

theorem down (ha : Expands D S (i+1) a X) : Expands D S i a (D.π • X) := by
  unfold Expands at *
  rw [smul_smul, ← pow_succ]
  exact ha

theorem conj (ha : Expands D S i a X) (d : L) :
    Expands D S i (d * a * d⁻¹) (S.M d * X * S.M (d⁻¹)) := by
  unfold Expands at *
  rw [map_mul, map_mul, ha, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, S.inverse']

private theorem diff_product (π : A) (i j : ℕ) (X Y : Mat A) :
    (1 + π ^ j • X) * (1 + π ^ i • Y) - (1 + π ^ i • Y) * (1 + π ^ j • X) =
    π ^ (i+j) • (X * Y - Y * X) := by
  rw [pow_add]
  simp only [add_mul, mul_add, mul_one, one_mul]
  simp only [smul_mul_assoc, mul_smul_comm]
  module

theorem comm {j : ℕ} (ha : Expands D S j a X) (hb : Expands D S i b Y) :
    Expands D S (i+j) (a * b * a⁻¹ * b⁻¹) ((X * Y - Y * X) * S.M (a⁻¹) * S.M (b⁻¹)) := by
  have hs : S.M (a * b) - S.M (b * a) = D.π ^ (i+j) • (X * Y - Y * X) := by
    unfold Expands at *
    rw [map_mul, map_mul, ha, hb]
    exact diff_product _ _ _ _ _
  have hm := congrArg (fun Z : Mat A => Z * S.M (a⁻¹) * S.M (b⁻¹)) hs
  dsimp only at hm
  rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one] at hm
  exact (sub_eq_iff_eq_add'.mp hm)

end Expands

/-- A representative of the group element may be chosen at each level.
For positive levels the residue of its coefficient is independent of this choice. -/
def Represents (i : ℕ) (g : G) (X : Mat A) : Prop :=
  ∃ a : L, S.q a = g ∧ Expands D S i a X

def level (i : ℕ) : Subgroup G where
  carrier := {g | ∃ X, Represents D S i g X}
  one_mem' := ⟨0, 1, map_one _, by simp [Expands]⟩
  mul_mem' := by
    rintro _ _ ⟨X, a, rfl, ha⟩ ⟨Y, b, rfl, hb⟩
    exact ⟨_, a * b, map_mul _ _ _, ha.mul hb⟩
  inv_mem' := by
    rintro _ ⟨X, a, rfl, ha⟩
    exact ⟨_, a⁻¹, map_inv _ _, ha.inv⟩

theorem normal (i : ℕ) : (level D S i).Normal := by
  constructor
  rintro _ ⟨X, a, rfl, ha⟩ g
  obtain ⟨d, rfl⟩ := S.onto g
  exact ⟨_, d * a * d⁻¹, by rw [map_mul, map_mul, map_inv], ha.conj d⟩

theorem down (i : ℕ) : level D S (i+1) ≤ level D S i := by
  rintro _ ⟨X, a, rfl, ha⟩
  exact ⟨_, a, rfl, ha.down⟩

theorem last : level D S D.e = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  rintro _ ⟨X, a, rfl, ha⟩
  exact S.trivial a (by simpa [Expands, D.nil] using ha)

open Classical in
def leading (i : ℕ) (g : G) : Mat B :=
  if h : ∃ X, Represents D S i g X then D.red.mapMatrix h.choose else 0

def coeff (i : ℕ) (g : G) : V B := entries (leading D S i g)

theorem leading_of {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {a : L} {X : Mat A}
    (ha : Expands D S i a X) : leading D S i (S.q a) = D.red.mapMatrix X := by
  have h : ∃ Y, Represents D S i (S.q a) Y := ⟨X, a, rfl, ha⟩
  rw [leading, dif_pos h]
  obtain ⟨b, hb, hy⟩ := h.choose_spec
  exact hy.unique ha hi he hb

theorem coeff_of {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {a : L} {X : Mat A}
    (ha : Expands D S i a X) : coeff D S i (S.q a) = entries (D.red.mapMatrix X) :=
  congrArg entries (leading_of D S hi he ha)

theorem matrix_coeff {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {a : L} {X : Mat A}
    (ha : Expands D S i a X) : matrix (coeff D S i (S.q a)) = D.red.mapMatrix X := by
  rw [coeff_of D S hi he ha]
  exact recover _ (D.trace_zero hi he ha (S.det a))

theorem coeff_mul {i : ℕ} {a b : G} (hi : 1 ≤ i) (he : i < D.e)
    (ha : a ∈ level D S i) (hb : b ∈ level D S i) :
    coeff D S i (a * b) = coeff D S i a + coeff D S i b := by
  obtain ⟨X, a, rfl, ha⟩ := ha
  obtain ⟨Y, b, rfl, hb⟩ := hb
  rw [← map_mul, coeff_of D S hi he (ha.mul hb), coeff_of D S hi he ha, coeff_of D S hi he hb,
    map_add, map_mul, ha.reduce hi, one_mul, map_add]

theorem coeff_ker {i : ℕ} {a : G} (hi : 1 ≤ i) (he : i < D.e)
    (ha : a ∈ level D S i) : coeff D S i a = 0 ↔ a ∈ level D S (i+1) := by
  constructor
  · intro h
    obtain ⟨X, a, rfl, ha⟩ := ha
    have hz : D.red.mapMatrix X = 0 := by
      rw [← matrix_coeff D S hi he ha, h]
      exact recover (0 : Mat B) (by simp)
    obtain ⟨Y, rfl⟩ := (D.red_zero X).mp hz
    refine ⟨Y, a, rfl, ?_⟩
    unfold Expands at *
    rw [smul_smul, ← pow_succ] at ha
    exact ha
  · rintro ⟨Y, a, rfl, hy⟩
    rw [coeff_of D S hi he hy.down, D.red_smul, D.red_π, zero_smul, map_zero]

theorem coeff_comm {i j : ℕ} {a b : G} (hj : 1 ≤ j) (hi : 1 ≤ i) (he : i+j < D.e)
    (ha : a ∈ level D S j) (hb : b ∈ level D S i) :
    a * b * a⁻¹ * b⁻¹ ∈ level D S (i+j) ∧
    coeff D S (i+j) (a * b * a⁻¹ * b⁻¹) = bracket (coeff D S j a) (coeff D S i b) := by
  obtain ⟨X, a, rfl, ha⟩ := ha
  obtain ⟨Y, b, rfl, hb⟩ := hb
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  refine ⟨⟨_, _, rfl, ha.comm hb⟩, ?_⟩
  rw [coeff_of D S (by omega) he (ha.comm hb),
    map_mul D.red.mapMatrix, map_mul D.red.mapMatrix, ha.inv.reduce hj,
    hb.inv.reduce hi, mul_one, mul_one, map_sub D.red.mapMatrix, map_mul D.red.mapMatrix,
    map_mul D.red.mapMatrix,
    ← matrix_coeff D S hj (by omega) ha, ← matrix_coeff D S hi (by omega) hb,
    ← matrix_bracket, entries_matrix]

/-- The filtration in the lifting theorem, realized by actual matrices.
This uses neither surjectivity of the coefficients nor smoothness. -/
def filtration : Filtration G B where
  e := D.e
  P := level D S
  coeff := coeff D S
  last := last D S
  mul := coeff_mul D S
  ker := coeff_ker D S
  comm := coeff_comm D S le_rfl

theorem hit {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {a : L} {X : Mat A}
    (ha : Expands D S i a X) :
    (filtration D S).Hit ⊤ i (entries (D.red.mapMatrix X)) :=
  ⟨S.q a, Subgroup.mem_top _, ⟨X, a, rfl, ha⟩, coeff_of D S hi he ha⟩

theorem coeff_conj {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) (d : L)
    {g : G} (hg : g ∈ level D S i) :
    coeff D S i (S.q d * g * (S.q d)⁻¹) =
      entries (ad (D.red.mapMatrix (S.M d)) (matrix (coeff D S i g))) := by
  obtain ⟨X, a, rfl, ha⟩ := hg
  rw [← map_inv, ← map_mul, ← map_mul, coeff_of D S hi he (ha.conj d),
    map_mul D.red.mapMatrix, map_mul D.red.mapMatrix, S.residue_inv D,
    ad_apply, matrix_coeff D S hi he ha]

theorem conjugate {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) (d : L)
    (v : V B) (h : (filtration D S).Hit ⊤ i v) :
    (filtration D S).Hit ⊤ i (entries (ad (D.red.mapMatrix (S.M d)) (matrix v))) := by
  obtain ⟨g, _, hg, rfl⟩ := h
  exact ⟨_, Subgroup.mem_top _, (normal D S i).conj_mem g hg (S.q d), coeff_conj D S hi he d hg⟩

/-- At the negative identity the sign of the coefficient must change. -/
theorem coeff_neg {i : ℕ} (hi : 1 ≤ i) (he : i < D.e)
    {s : L} (hs : S.M s = -1) (hq : S.q s = 1) {a : L} {X : Mat A}
    (ha : S.M a = -1 + D.π ^ i • X) :
    S.q a ∈ (filtration D S).P i ∧ (filtration D S).coeff i (S.q a) =
      entries (-(D.red.mapMatrix X)) := by
  have h : Expands D S i (s * a) (-X) := by
    unfold Expands
    rw [map_mul, hs, ha, neg_one_mul, neg_add, neg_neg, smul_neg]
  have hq' : S.q (s * a) = S.q a := by rw [map_mul, hq, one_mul]
  refine ⟨⟨_, s*a, hq', h⟩, ?_⟩
  rw [← hq', ← map_neg]
  exact coeff_of D S hi he h

namespace RingData

theorem isUnit_of_red (a : A) (h : D.red a = 1) : IsUnit a := by
  have hn : IsNilpotent (1 - a) := by
    obtain ⟨z, hz⟩ := (D.ker (1 - a)).mp (by rw [map_sub, map_one, h, sub_self])
    exact ⟨D.e, by rw [hz, mul_pow, D.nil, zero_mul]⟩
  simpa using hn.isUnit_one_sub

theorem red_trace (X : Mat A) : (D.red.mapMatrix X).trace = D.red X.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
  rfl

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]

theorem half_lift (two : (2 : ZMod p) ≠ 0) : ∃ c : A, D.red c * 2 = 1 := by
  refine ⟨((2 : ZMod p)⁻¹.val : ℕ), ?_⟩
  have e := congrArg (algebraMap (ZMod p) B) (ZMod.natCast_zmod_val (2 : ZMod p)⁻¹)
  rw [map_natCast] at e
  rw [map_natCast, e]
  simpa [map_ofNat] using congrArg (algebraMap (ZMod p) B) (inv_mul_cancel₀ two)

/-- From the golden trace and odd characteristic, the complementary
factor is a unit already over the original ring. -/
theorem complement (two : (2 : ZMod p) ≠ 0) {X : A}
    (hx : (D.red X)^2 = D.red X + 1) : IsUnit (X^2 + X - 1) := by
  obtain ⟨c, hc⟩ := D.half_lift two
  apply isUnit_of_mul_isUnit_right (x := c * (X - 1))
  apply D.isUnit_of_red
  rw [map_mul, map_mul, map_sub, map_one, map_sub, map_add, map_pow, map_one, hx]
  linear_combination 2 * D.red c * hx + hc

end RingData

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]

include D in
theorem RingData.two (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] :
    (2 : ZMod p) ≠ 0 := by
  intro h
  exact D.odd (by simpa [map_ofNat] using congrArg (algebraMap (ZMod p) B) h)

/-- The arithmetic data for the two generators. The matrix of T is
specified by its lift, with no hypothesis on its fifth power. -/
structure Generators (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] where
  r : L
  t : L
  trace_r : (S.M r).trace = 0
  trace_rt : (S.M r * S.M t).trace = -1
  parameter : let z := (S.M t).trace^2 - 2
              D.π = z^2 + z - 1
  golden : (D.red (S.M t).trace)^2 = D.red (S.M t).trace + 1
  expand : ∀ y : B, ∃ a b : ZMod p, y = algebraMap (ZMod p) B a +
            D.red (S.M t).trace * algebraMap (ZMod p) B b
  rank : Module.finrank (ZMod p) B = 2

namespace Generators
variable {D S} (T : Generators D S p)

theorem pair : Pair (D.red (S.M T.t).trace) (D.red.mapMatrix (S.M T.r))
    (D.red.mapMatrix (S.M T.t)) where
  det_R := by rw [← RingHom.map_det, S.det, map_one]
  det_T := by rw [← RingHom.map_det, S.det, map_one]
  trace_R := by rw [D.red_trace, T.trace_r, map_zero]
  trace_T := D.red_trace _
  trace_RT := by rw [← map_mul, D.red_trace, T.trace_rt, map_neg, map_one]
  root := T.golden

theorem square_r : S.M (T.r^2) = -1 := by
  rw [map_pow, pow_two, square_of_det_one (S.det _), T.trace_r, zero_smul, zero_sub]

/-- The signed coefficient rule at T⁵ and covariance under both
generators follow from the matrix filtration. -/
def lift (hs : S.q (T.r^2) = 1) : Lift A B G p (filtration D S) where
  q := D.red
  X := (S.M T.t).trace
  t := (S.M T.t).trace^2 - 2
  M := S.M T.t
  g := S.q T.t
  R := D.red.mapMatrix (S.M T.r)
  det := S.det _
  trace := rfl
  relation := by ring
  complement := D.complement (D.two p) T.golden
  pair := T.pair
  two := D.two p
  expand := T.expand
  rank := T.rank
  coeff := by
    intro Y h
    rw [← map_pow]
    apply coeff_neg D S le_rfl D.length T.square_r hs
    rw [map_pow, T.parameter, pow_one]
    exact h
  conj := by
    rintro _ (rfl | rfl) <;> exact conjugate D S le_rfl D.length _

/-- All traceless coefficients occur at every positive layer below e. -/
theorem full (hs : S.q (T.r^2) = 1) {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) (v : V B) :
    (filtration D S).Hit ⊤ i v := by
  let d := (T.lift hs).data
  by_cases h : i = 1
  · exact h.symm ▸ d.full D.length v
  exact (filtration D S).fill_layers ⊤ d.half d.two_half (0 : V B →ₗ[ZMod p] ZMod p)
    0 (.inl rfl) (fun u _ => d.full D.length u) (by omega) he v

end Generators

section Quotient

variable (M : L →* Mat A)

/-- The subgroup giving the quotient of the lift image by common signs. -/
def signKernel : Subgroup L where
  carrier := {a | M a = 1 ∨ M a = -1}
  one_mem' := .inl (map_one _)
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;> simp [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    have e : M (a⁻¹) * M a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rcases ha with ha | ha
    · exact .inl (by simpa [ha] using e)
    · right
      rw [ha, mul_neg, mul_one] at e
      exact neg_eq_iff_eq_neg.mp e

instance signKernel_normal : (signKernel M).Normal := by
  constructor
  intro a ha d
  have e : M d * M (d⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rcases ha with ha | ha
  · exact .inl (by rw [map_mul, map_mul, ha, mul_one, e])
  · exact .inr (by rw [map_mul, map_mul, ha, mul_neg, mul_one, neg_mul, e])

def projective (hd : ∀ a, (M a).det = 1) : Realization L (L ⧸ signKernel M) A where
  M := M
  det := hd
  q := QuotientGroup.mk' _
  onto := QuotientGroup.mk'_surjective _
  trivial a h := (QuotientGroup.eq_one_iff a).mpr (.inl h)
  signs a h := (QuotientGroup.eq_one_iff a).mp h

theorem projective_sign (hd : ∀ a, (M a).det = 1) (a : L) :
    (projective M hd).q a = 1 ↔ M a = 1 ∨ M a = -1 :=
  QuotientGroup.eq_one_iff a

theorem projective_full (hd : ∀ a, (M a).det = 1)
    (T : Generators D (projective M hd) p) {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) (v : V B) :
    (filtration D (projective M hd)).Hit ⊤ i v :=
  T.full ((projective_sign M hd _).mpr (.inr T.square_r)) hi he v

variable (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A))

/-- The matrix representation of an arbitrary subgroup of SL₂(A). -/
def inclusion : H →* Mat A where
  toFun a := a.val.val
  map_mul' _ _ := rfl
  map_one' := rfl

/-- Without projectivization. -/
def linear : Realization H H A where
  M := inclusion H
  det a := Matrix.SpecialLinearGroup.det_coe a.val
  q := MonoidHom.id H
  onto := Function.surjective_id
  trivial _ h := Subtype.ext (Subtype.ext h)
  signs a h := .inl (congrArg (inclusion H) (show a = 1 from h) |>.trans (map_one _))

/-- Modulo the common sign in the actual matrix subgroup. -/
def moduloSign : Realization H (H ⧸ signKernel (inclusion H)) A :=
  projective (inclusion H) fun a => Matrix.SpecialLinearGroup.det_coe a.val

end Quotient

/-- Scalar modulo the ith power. No choice of a sign is part of this test. -/
def ScalarMod (i : ℕ) (a : L) : Prop :=
  ∃ (c : A) (X : Mat A), S.M a = c • (1 : Mat A) + D.π ^ i • X

theorem scalar_of_mem {i : ℕ} {a : L} (ha : S.q a ∈ level D S i) :
    ScalarMod D S i a := by
  obtain ⟨X, b, hb, h⟩ := ha
  unfold Expands at h
  rcases S.eq_or_neg hb.symm with e | e
  · exact ⟨1, X, by rw [one_smul, e, h]⟩
  · exact ⟨-1, -X, by rw [neg_smul, one_smul, smul_neg, e, h, neg_add]⟩

private theorem det_scalar (c u : A) (X : Mat A) :
    (c • (1 : Mat A) + u • X).det = c^2 + u * (c * X.trace + u * X.det) := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- Once a scalar has sign + modulo the parameter, determinant one
forces the same sign at every level, including over a split ring. -/
theorem mem_of_scalar_one (half : ∃ δ : A, D.red δ * 2 = 1)
    {i : ℕ} {a : L} {c : A} {X : Mat A}
    (h : S.M a = c • (1 : Mat A) + D.π ^ i • X) (hc : D.red c = 1) :
    S.q a ∈ level D S i := by
  obtain ⟨δ, hδ⟩ := half
  have hu : IsUnit (c+1) := by
    apply isUnit_of_mul_isUnit_right (x := δ)
    apply D.isUnit_of_red
    rw [map_mul, map_add, hc, map_one, one_add_one_eq_two, hδ]
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hd := S.det a
  rw [h, det_scalar] at hd
  let k := -(c * X.trace + D.π ^ i * X.det) * w
  have he : c = 1 + D.π ^ i * k := by
    unfold k
    linear_combination w * hd - (c-1) * hw
  refine ⟨k • (1 : Mat A) + X, a, rfl, ?_⟩
  unfold Expands
  rw [h, he, add_smul, one_smul, smul_add, smul_smul, add_assoc]

/-- Equality of projective and signed kernels at every level reduces
to a single assertion about the signs of residue scalars. -/
theorem mem_iff_scalar (half : ∃ δ : A, D.red δ * 2 = 1)
    {s : L} (hs : S.M s = -1) (hq : S.q s = 1)
    (common : ∀ a (c : B), D.red.mapMatrix (S.M a) = c • (1 : Mat B) → c = 1 ∨ c = -1)
    {i : ℕ} (hi : 1 ≤ i) (a : L) : S.q a ∈ level D S i ↔ ScalarMod D S i a := by
  refine ⟨scalar_of_mem D S, ?_⟩
  rintro ⟨c, X, h⟩
  have e : D.red.mapMatrix (S.M a) = D.red c • (1 : Mat B) := by
    rw [h, map_add, D.red_smul, map_one, D.red_smul, D.red_pow hi, zero_smul, add_zero]
  rcases common a _ e with hc | hc
  · exact mem_of_scalar_one D S half h hc
  · have hs' : S.M (s*a) = (-c) • (1 : Mat A) + D.π ^ i • (-X) := by
      rw [map_mul, hs, neg_one_mul, h, neg_add, neg_smul, smul_neg]
    have m := mem_of_scalar_one D S half hs' (by rw [map_neg, hc, neg_neg])
    rwa [map_mul, hq, one_mul] at m

namespace Generators
variable {D S} (T : Generators D S p)

/-- Spherical relation words in the group of lifts. -/
def relators : Set L := {T.r^2, T.t^5, (T.r*T.t)^3}

theorem signs_of_relators :
    Subgroup.normalClosure T.relators ≤
      signKernel (D.red.mapMatrix.toMonoidHom.comp S.M) := by
  apply Subgroup.normalClosure_le_normal
  intro a ha
  change D.red.mapMatrix (S.M a) = 1 ∨ D.red.mapMatrix (S.M a) = -1
  rcases ha with rfl | rfl | h
  · right
    rw [T.square_r, map_neg, map_one]
  · right
    rw [map_pow, map_pow, T.pair.fifth_T]
  · left
    change a = _ at h
    rw [h, map_pow, map_mul, map_pow, map_mul, T.pair.cube_RT]

/-- The remaining group input is the relation description of the
spherical projective kernel. No higher-level scalar test is required. -/
theorem projective_level (hs : S.q (T.r^2) = 1)
    (spherical : ∀ a (c : B), D.red.mapMatrix (S.M a) = c • (1 : Mat B) →
      a ∈ Subgroup.normalClosure T.relators)
    {i : ℕ} (hi : 1 ≤ i) (a : L) : S.q a ∈ level D S i ↔ ScalarMod D S i a := by
  refine mem_iff_scalar D S (D.half_lift (D.two p)) T.square_r hs ?_ hi a
  intro b c h
  have he : D.red.mapMatrix (S.M b) = 1 ∨ D.red.mapMatrix (S.M b) = -1 :=
    T.signs_of_relators (spherical b c h)
  rw [h] at he
  rcases he with e | e
  · exact .inl (by simpa using congrArg (fun Z : Mat B => Z 0 0) e)
  · exact .inr (by simpa using congrArg (fun Z : Mat B => Z 0 0) e)

end Generators

/-- The order calculation at the square uses only the first coefficient. -/
theorem coeff_pow {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) {a : G} (ha : a ∈ level D S i)
    (n : ℕ) : coeff D S i (a^n) = n • coeff D S i a := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact (coeff_ker D S hi he ((level D S i).one_mem)).mpr ((level D S (i+1)).one_mem)
  | succ n ih =>
    rw [pow_succ, coeff_mul D S hi he ((level D S i).pow_mem ha n) ha, ih, succ_nsmul]

namespace Generators
open FirstLayer
variable {D S} (T : Generators D S p) {Q : Type*} [Group Q]

theorem fifth_nonzero (hs : S.q (T.r^2) = 1) :
    (S.q T.t)^5 ∈ level D S 1 ∧ coeff D S 1 ((S.q T.t)^5) ≠ 0 := by
  let d := T.lift hs
  have he : coeff D S 1 ((S.q T.t)^5) = d.data.frame.chart (vectors d.data.x 0) := by
    rw [d.data.chart]
    simpa [vectors, build] using d.fifth.2
  refine ⟨d.fifth.1, ?_⟩
  rw [he]
  intro hz
  have h : vectors d.data.x 0 = 0 := d.data.frame.chart.injective (hz.trans (map_zero _).symm)
  have he' : (1 : B) = 0 := congrArg (fun z : V B => z.2.1) h
  exact D.odd (by rw [← one_add_one_eq_two, he', zero_add])

theorem not_mem_one : S.q T.t ∉ level D S 1 := by
  intro h
  obtain ⟨c, X, hc⟩ := scalar_of_mem D S h
  have eq : D.red.mapMatrix (S.M T.t) = D.red c • (1 : Mat B) := by
    rw [hc, map_add, D.red_smul, map_one, D.red_smul, pow_one, D.red_π, zero_smul, add_zero]
  have e := T.pair.trace_RT
  rw [eq, mul_smul_comm, mul_one, Matrix.trace_smul, T.pair.trace_R, smul_zero] at e
  have he : (1 : B) = 0 := neg_eq_zero.mp e.symm
  exact D.odd (by rw [← one_add_one_eq_two, he, zero_add])

theorem order_residue (hs : S.q (T.r^2) = 1) (ρ : G →* Q) (ker : ρ.ker = level D S 1) :
    orderOf (ρ (S.q T.t)) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [← map_pow, ← MonoidHom.mem_ker, ker]
    exact (T.fifth_nonzero hs).1
  · rw [ne_eq, ← MonoidHom.mem_ker, ker]
    exact T.not_mem_one

theorem order_fifth (hs : S.q (T.r^2) = 1) (ρ : G →* Q) (ker : ρ.ker = level D S 2) :
    orderOf ((ρ (S.q T.t))^5) = p := by
  obtain ⟨ha, hn⟩ := T.fifth_nonzero hs
  rw [← map_pow]
  apply orderOf_eq_prime
  · rw [← map_pow, ← MonoidHom.mem_ker, ker]
    apply (coeff_ker D S le_rfl D.length ((level D S 1).pow_mem ha p)).mp
    rw [coeff_pow D S le_rfl D.length ha, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  · rw [ne_eq, ← MonoidHom.mem_ker, ker]
    exact fun h => hn ((coeff_ker D S le_rfl D.length ha).mpr h)

theorem order_square (hs : S.q (T.r^2) = 1) (ρ : G →* Q) (ker : ρ.ker = level D S 2) :
    orderOf (ρ (S.q T.t)) = 5*p := by
  letI := normal D S 1
  let α := QuotientGroup.mk' (level D S 1)
  have h₅ := T.order_residue hs α (QuotientGroup.ker_mk' _)
  have hd : 5 ∣ orderOf (ρ (S.q T.t)) := by
    rw [← h₅, orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker,
      show α.ker = level D S 1 from QuotientGroup.ker_mk' _]
    apply down D S 1
    rw [← ker, MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  have ht := T.order_fifth hs ρ ker
  rw [orderOf_pow' _ (by decide : (5:ℕ) ≠ 0), Nat.gcd_eq_right hd] at ht
  exact (Nat.mul_div_cancel' hd).symm.trans (congrArg (5 * ·) ht)

theorem cube : S.q (T.r*T.t)^3 = 1 := by
  have h : (S.M T.r * S.M T.t)^2 = -(S.M T.r * S.M T.t) - 1 := by
    rw [pow_two, square_of_det_one (by rw [Matrix.det_mul, S.det, S.det, one_mul]),
        T.trace_rt, neg_smul, one_smul]
  rw [← map_pow]
  apply S.trivial
  rw [map_pow, map_mul, pow_succ, h, sub_mul, neg_mul, one_mul, ← pow_two, h]
  module

/-- All three orders at the square, in either residue algebra. -/
theorem orders (hs : S.q (T.r^2) = 1) (ρ : G →* Q) (ker : ρ.ker = level D S 2) :
    orderOf (ρ (S.q T.r)) = 2 ∧ orderOf (ρ (S.q (T.r*T.t))) = 3 ∧
      orderOf (ρ (S.q T.t)) = 5*p := by
  have ht := T.order_square hs ρ ker
  have hr : ρ (S.q T.r) ^ 2 = 1 := by rw [← map_pow, ← map_pow, hs, map_one]
  have hc : ρ (S.q (T.r*T.t)) ^ 3 = 1 := by rw [← map_pow, T.cube, map_one]
  have hp := (Fact.out : p.Prime).pos
  refine ⟨orderOf_eq_prime hr ?_, orderOf_eq_prime hc ?_, ht⟩
  · intro h
    rw [map_mul, map_mul, h, one_mul] at hc
    have hu := Nat.le_of_dvd (by decide : 0 < 3) (orderOf_dvd_iff_pow_eq_one.mpr hc)
    omega
  · rw [map_mul, map_mul]
    intro h
    have eq : ρ (S.q T.t) = (ρ (S.q T.r))⁻¹ := eq_inv_of_mul_eq_one_right h
    have h₂ : ρ (S.q T.t)^2 = 1 := by rw [eq, inv_pow, hr, inv_one]
    have hu := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr h₂)
    omega

end Generators

namespace RingData

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Every principal power quotient in a domain has the required
annihilator property. The parameter need not be prime. -/
def principal (u : R) (hu : u ≠ 0) (e : ℕ) (he : 2 ≤ e) (h₂ : ¬ u ∣ 2) :
    RingData (R ⧸ Ideal.span {u^e}) (R ⧸ Ideal.span {u}) where
  π := Ideal.Quotient.mk _ u
  e := e
  length := he
  red := Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self u (by omega : e ≠ 0)))
  nil := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  ker := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    constructor
    · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rintro ⟨y, rfl⟩
      exact ⟨Ideal.Quotient.mk _ y, map_mul _ _ _⟩
    · rintro ⟨z, hz⟩
      rw [hz, map_mul, Ideal.Quotient.factor_mk,
        show Ideal.Quotient.mk (Ideal.span {u}) u = 0 by
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton], zero_mul]
  ann := by
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨y, hy⟩ := ha
    refine ⟨y, mul_left_cancel₀ (pow_ne_zero (e-1) hu) ?_⟩
    rw [hy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  odd := by
    simpa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] using h₂

omit [IsDomain R] in
/-- The kernel of actual reduction to a shorter principal power. -/
theorem principal_kernel (u : R) (e i : ℕ) (hi : i ≤ e) (a : R ⧸ Ideal.span {u^e}) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow u hi)) a = 0 ↔
      ∃ z, a = (Ideal.Quotient.mk _ u)^i * z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  constructor
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨y, rfl⟩
    exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, map_pow]⟩
  · rintro ⟨z, hz⟩
    rw [hz, map_mul, ← map_pow, Ideal.Quotient.factor_mk, show
      Ideal.Quotient.mk (Ideal.span {u^i}) (u^i) = 0 by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton], zero_mul]

end RingData

section Reduction
variable {C : Type*} [CommRing C] (M : L →* Mat A) (f : A →+* C)

/-- Reduction between the two common-sign images. -/
def reduction :
    L ⧸ signKernel M →* L ⧸ signKernel (f.mapMatrix.toMonoidHom.comp M) :=
  QuotientGroup.map _ _ (MonoidHom.id L) (by
    intro a ha
    change f.mapMatrix (M a) = 1 ∨ f.mapMatrix (M a) = -1
    rcases ha with h | h
    · exact .inl (by rw [h, map_one])
    · exact .inr (by rw [h, map_neg, map_one]))

theorem reduction_eq (hd : ∀ a, (M a).det = 1) (a : L) :
    reduction M f ((projective M hd).q a) = 1 ↔
      f.mapMatrix (M a) = 1 ∨ f.mapMatrix (M a) = -1 := by
  exact QuotientGroup.eq_one_iff (N := signKernel (f.mapMatrix.toMonoidHom.comp M)) a

theorem expansion_iff {i : ℕ} (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) (N : Mat A) :
    f.mapMatrix N = 1 ↔ ∃ X : Mat A, N = 1 + D.π^i • X := by
  constructor
  · intro hn
    have hz : f.mapMatrix (N - 1) = 0 := by rw [map_sub, map_one, hn, sub_self]
    have h (j k : Fin 2) : ∃ z, (N - 1) j k = D.π^i * z :=
      (hf _).mp (congrArg (fun Z : Mat C => Z j k) hz)
    choose y hy using h
    exact ⟨Matrix.of y, sub_eq_iff_eq_add'.mp (Matrix.ext fun j k => hy j k)⟩
  · rintro ⟨X, rfl⟩
    have hz : f.mapMatrix (D.π^i • X) = 0 :=
      Matrix.ext fun j k => (hf _).mpr ⟨X j k, rfl⟩
    rw [map_add, map_one, hz, add_zero]

/-- The subgroup used by the filtration is exactly the kernel of the
actual reduction map. A lift of −I is provided by the square of R. -/
theorem reduction_ker (hd : ∀ a, (M a).det = 1) {s : L} (hs : M s = -1)
    {i : ℕ} (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    (reduction M f).ker = (filtration D (projective M hd)).P i := by
  ext g
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := (projective M hd).onto g
    rcases (reduction_eq M f hd a).mp h with ha | ha
    · obtain ⟨X, hx⟩ := (expansion_iff D f hf _).mp ha
      exact ⟨X, a, rfl, hx⟩
    · have hsa : f.mapMatrix (M (s*a)) = 1 := by
        rw [map_mul, map_mul, hs, map_neg, map_one, ha, neg_mul_neg, one_mul]
      obtain ⟨X, hx⟩ := (expansion_iff D f hf _).mp hsa
      exact ⟨X, s*a, by rw [map_mul, (projective_sign M hd _).mpr (.inr hs), one_mul], hx⟩
  · rintro ⟨X, a, rfl, hx⟩
    exact (reduction_eq M f hd a).mpr (.inl ((expansion_iff D f hf _).mpr ⟨X, hx⟩))

theorem reduction_orders (hd : ∀ a, (M a).det = 1)
    (T : Generators D (projective M hd) p) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z) :
    let ψ := (reduction M f).comp (projective M hd).q
    orderOf (ψ T.r) = 2 ∧ orderOf (ψ (T.r*T.t)) = 3 ∧ orderOf (ψ T.t) = 5*p :=
  T.orders ((projective_sign M hd _).mpr (.inr T.square_r))
    (reduction M f) (reduction_ker D M f hd T.square_r hf)

end Reduction

/-- The layer homomorphism, without a surjectivity assumption. -/
def layerHom {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) : level D S i →* Multiplicative (V B) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (coeff D S i g.val))
    (fun a b => congrArg Multiplicative.ofAdd (coeff_mul D S hi he a.property b.property))

theorem layerHom_ker {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) :
    (layerHom D S hi he).ker = (level D S (i+1)).subgroupOf (level D S i) :=
  Subgroup.ext fun g => coeff_ker D S hi he g.property

namespace Generators
variable {D S} (T : Generators D S p)

/-- The successive quotient is the additive group of the full
traceless space, for every positive layer below e. -/
def layerEquiv (hs : S.q (T.r^2) = 1) {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) :
    letI := (normal D S (i+1)).subgroupOf (level D S i)
    (level D S i ⧸ (level D S (i+1)).subgroupOf (level D S i)) ≃* Multiplicative (V B) := by
  letI := (normal D S (i+1)).subgroupOf (level D S i)
  refine (QuotientGroup.quotientMulEquivOfEq (layerHom_ker D S hi he).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (layerHom D S hi he) ?_)
  intro v
  obtain ⟨g, _, hg, eq⟩ := T.full hs hi he (Multiplicative.toAdd v)
  exact ⟨⟨g, hg⟩, congrArg Multiplicative.ofAdd eq⟩

theorem layer_card (hs : S.q (T.r^2) = 1) {i : ℕ} (hi : 1 ≤ i) (he : i < D.e) :
    Nat.card (level D S i ⧸ (level D S (i+1)).subgroupOf (level D S i)) = p^6 := by
  letI := (normal D S (i+1)).subgroupOf (level D S i)
  haveI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  rw [Nat.card_congr (T.layerEquiv hs hi he).toEquiv, Nat.card_congr Multiplicative.toAdd]
  unfold V
  rw [Nat.card_prod, Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod p), T.rank,
    Nat.card_eq_fintype_card, ZMod.card]
  ring

theorem level_card (hs : S.q (T.r^2) = 1) {i : ℕ} (hi : 1 ≤ i) (he : i ≤ D.e) :
    Nat.card (level D S i) = p^(6*(D.e-i)) := by
  induction he using Nat.decreasingInduction with
  | self =>
    rw [last, Nat.sub_self, mul_zero, pow_zero]
    exact Nat.card_of_subsingleton (1 : (⊥ : Subgroup G))
  | of_succ i h ih =>
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
          ((level D S (i+1)).subgroupOf (level D S i)), T.layer_card hs hi h,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (down D S i)).toEquiv, ih (by omega),
        ← pow_add, show 6 + 6 * (D.e - (i+1)) = 6 * (D.e-i) by omega]

end Generators

section Classification
open AllLevels Module
variable {C E I U : Type*} [CommRing C] [Group E] [Fintype I]
  {N : I → Type*} [∀ i, Group (N i)] {K : I → Subgroup L} {π : L →* E}
  {ψ : ∀ i, L →* N i} {H₀ : Subgroup L} [AddCommGroup U]
  [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] [FiniteDimensional (ZMod p) B]
  {u₀ : V B →ₗ[ZMod p] U} {b m : ℕ}

variable (M : L →* Mat A) (hd : ∀ a, (M a).det = 1)
  (T : Generators D (projective M hd) p) (f : A →+* C)

omit [FiniteDimensional (ZMod p) B] in
private theorem sign_correction (hπ : ∀ a, M a = 1 → π a = 1) (hs : T.r^2 ∈ H₀) :
    ∀ y ∈ (projective M hd).q.ker, ∃ z ∈ H₀, π z = π y := by
  intro y hy
  rcases (projective_sign M hd y).mp hy with h | h
  · exact ⟨1, H₀.one_mem, (map_one _).trans (hπ _ h).symm⟩
  · have eq : M (T.r^2 * y) = 1 := by
      rw [map_mul, show M (T.r^2) = -1 from T.square_r, h, neg_mul_neg, one_mul]
    have h₁ := hπ _ eq
    rw [map_mul] at h₁
    exact ⟨(T.r^2)⁻¹, H₀.inv_mem hs, (map_inv _ _).trans (eq_inv_of_mul_eq_one_right h₁).symm⟩

/-- Classification in terms of actual common-sign reductions. The
filtration, the fifth coefficient, conjugation, the square kernel, and
the sign correction have all been constructed from the matrices. -/
theorem sphere_iff (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z)
    (genus : Subgroup L → ℕ) (tower : Tower genus)
    (a : Sheets H₀ (genus H₀)) (blocks : Blocks K π ψ)
    (bounds : ∀ i, (∃ h ∈ K i, ∃ y, a.action h y ≠ y) → Estimates a)
    (hπ : ∀ x, M x = 1 → π x = 1) (hs : T.r^2 ∈ H₀) (hp : 5 < p)
    (klein : genus ((level D (projective M hd) 1).comap (projective M hd).q) = 0)
    (square : let P := projective M hd
              let d := T.lift ((projective_sign M hd _).mpr (.inr T.square_r))
              let U₂ := ((H₀.map P.q).map (reduction M f)).comap (reduction M f)
              SquareData (filtration D P) U₂ d.data.frame.axes u₀ p b m (genus (U₂.comap P.q))) :
    genus H₀ = 0 ↔ (∀ i, K i ≤ a.action.ker) ∧
      level D (projective M hd) 2 ≤ H₀.map (projective M hd).q ∧
      (level D (projective M hd) 1 ≤ H₀.map (projective M hd).q ∨
        (finrank (ZMod p) U = 1 ∧ b = 2)) := by
  let d := T.lift ((projective_sign M hd _).mpr (.inr T.square_r))
  exact d.sphere_iff genus tower a blocks bounds (projective M hd).q H₀ le_rfl
    (sign_correction D M hd T hπ hs) (reduction M f) (reduction_ker D M f hd T.square_r hf)
    D.length (down D _ 1) hp klein square

end Classification

end
end FourteenCovers.Congruence

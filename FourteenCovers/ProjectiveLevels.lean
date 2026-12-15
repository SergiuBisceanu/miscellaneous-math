import FourteenCovers.Congruence
import FourteenCovers.ProjectiveImage

/-!
# Common signs at every power of the parameter

At the residue level the derivative term in the flag certificate vanishes.
Each nonidentity flag has a nonscalar coordinate equal up to sign to
1, x, or x+1. These are units since x²=x+1. Thus a scalar word is already
a common sign, even over a product. The sixty residue classes are counted
directly, without a presentation theorem for spherical triangle groups.
-/

namespace FourteenCovers.Congruence
open AxisMatrices FlagTable Voltage
noncomputable section

namespace Residue

variable {B : Type*} [CommRing B]

/-- Short list of integer pairs giving units at every golden root. -/
private def marked (z : FlagTable.Pair) : Prop :=
  z = (1,0) ∨ z = (-1,0) ∨ z = (0,1) ∨ z = (0,-1) ∨ z = (1,1) ∨ z = (-1,-1)

private instance (z : FlagTable.Pair) : Decidable (marked z) := by
  unfold marked
  infer_instance

private theorem marked_row : ∀ i : Flag, i = 0 ∨
    marked (row i).base.2.1 ∨ marked (row i).base.2.2.1 ∨ marked (row i).base.2.2.2 := by
  decide +kernel

variable (E : Matrices B)

private theorem num_unit (z : FlagTable.Pair) (h : marked z) : IsUnit (E.num z) := by
  have hx : IsUnit E.x := by
    have e : E.x * (E.x - 1) = 1 := by linear_combination E.golden
    exact isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one)
  have hy : IsUnit (1 + E.x) := by rw [add_comm, ← E.golden]; exact hx.pow 2
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Matrices.num]
  · simp [Matrices.num]
  · simpa [Matrices.num] using hx
  · simpa [Matrices.num] using hx.neg
  · simpa [Matrices.num] using hy
  · simpa [Matrices.num, neg_add, add_comm] using hy.neg

theorem scalar_row [Nontrivial B] (i : Flag) (k : B)
    (h : E.eval (row i).base = k • (1 : Mat B)) : i = 0 := by
  let z := (row i).base
  have e : (E.num z.1 - k) • (1 : Mat B) + E.num z.2.1 • E.R +
      E.num z.2.2.1 • E.T + E.num z.2.2.2 • (E.R*E.T) = 0 := by
    change E.eval z = _ at h
    rw [← sub_eq_zero, Matrices.eval] at h
    rw [sub_smul, sub_add_eq_add_sub, sub_add_eq_add_sub, sub_add_eq_add_sub]
    exact h
  obtain ⟨_, hb, hc, hd⟩ := E.independent _ _ _ _ e
  rcases marked_row i with h₀ | h₁ | h₂ | h₃
  · exact h₀
  · exact ((num_unit E _ h₁).ne_zero hb).elim
  · exact ((num_unit E _ h₂).ne_zero hc).elim
  · exact ((num_unit E _ h₃).ne_zero hd).elim

theorem read (h : E.e = 0) (w : Word) :
    E.word w = orientation w • E.eval (row (flagOf w)).base := by
  induction w with
  | nil => simp [Matrices.word, orientation, flagOf, start_base, initial, Matrices.eval, Matrices.num]
  | cons b w ih =>
    rw [Matrices.word, ih, mul_smul_comm, E.evaluate, h, zero_smul, add_zero, base_step,
      E.eval_smul, orientation, flagOf, mul_smul]

theorem scalar_word [Nontrivial B] (h : E.e = 0) (w : Word) :
    (∃ k : B, E.word w = k • (1 : Mat B)) ↔ flagOf w = 0 := by
  rw [read E h w]
  constructor
  · rintro ⟨k, hk⟩
    rcases orientation_pm w with ho | ho
    · rw [ho, one_smul] at hk
      exact scalar_row E _ _ hk
    · rw [ho, neg_smul, one_smul] at hk
      exact scalar_row E _ (-k) (by rw [neg_smul, ← hk, neg_neg])
  · intro h₀
    exact ⟨(orientation w : B), by simp [h₀, start_base, initial, Matrices.eval, Matrices.num,
      Int.cast_smul_eq_zsmul]⟩

theorem sign_word [Nontrivial B] (h : E.e = 0) (w : Word) :
    (E.word w = 1 ∨ E.word w = -1) ↔ flagOf w = 0 := by
  constructor
  · rintro (he | he)
    · exact (scalar_word E h w).mp ⟨1, by rw [one_smul, he]⟩
    · exact (scalar_word E h w).mp ⟨-1, by rw [neg_smul, one_smul, he]⟩
  · intro h₀
    rw [read E h w, h₀, start_base]
    have he : E.eval initial = 1 := by simp [Matrices.eval, Matrices.num, initial]
    rw [he]
    rcases orientation_pm w with ho | ho <;> simp [ho]

theorem next_injective (b : Bool) : Function.Injective (nextFlag b) := by
  cases b
  · exact (Voltage.t.base 4 (fun i => congrArg Prod.fst (returns i).2.2.1)).injective
  · exact (Voltage.r.base 1 (fun i => congrArg Prod.fst (returns i).1)).injective

theorem flag_cancel (z u v : Word) :
    flagOf (z ++ u) = flagOf (z ++ v) ↔ flagOf u = flagOf v := by
  induction z with
  | nil => rfl
  | cons b z ih => rw [List.cons_append, List.cons_append, flagOf, flagOf,
      (next_injective b).eq_iff, ih]

theorem flag_surj : Function.Surjective flagOf := by
  have hw (n a : ℕ) : ∃ w, flagOf w = walk n a := by
    induction n generalizing a with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      rw [walk]
      split
      · exact ⟨[], rfl⟩
      · obtain ⟨w, hw⟩ := ih (a / 2)
        rw [← hw]
        split
        · exact ⟨true :: w, rfl⟩
        · exact ⟨false :: w, rfl⟩
  intro i
  exact (spanning i) ▸ hw 10 (path i)

variable {L Q : Type*} [Group L] [Group Q]

def word (a b : L) : Word → L
  | [] => 1
  | c :: w => (if c then a else b) * word a b w

theorem map_word (a b : L) (q : L →* Q) (w : Word) :
    q (word a b w) = word (q a) (q b) w := by
  induction w with
  | nil => simp [word]
  | cons c w ih => cases c <;> simp [word, ih]

theorem matrix_word (N : L →* Mat B) (a b : L) (ha : N a = E.R) (hb : N b = E.T) (w : Word) :
    N (word a b w) = E.word w := by
  induction w with
  | nil => simp [word, Matrices.word]
  | cons c w ih => cases c <;> simp [word, Matrices.word, Matrices.generator, ih, ha, hb]

theorem append (a b : Q) (u v : Word) :
    word a b (u ++ v) = word a b u * word a b v := by
  induction u with
  | nil => simp [word]
  | cons c w ih => rw [List.cons_append, word, ih, word, mul_assoc]

theorem positive_inverse {a b : Q} (ha : a^2 = 1) (hb : b^5 = 1) (w : Word) :
    ∃ z, word a b z = (word a b w)⁻¹ := by
  have letter (c : Bool) : ∃ z, word a b z = (if c then a else b)⁻¹ := by
    cases c
    · refine ⟨[false,false,false,false], ?_⟩
      apply mul_right_cancel (b := b)
      simpa [word, pow_succ, mul_assoc] using hb
    · refine ⟨[true], ?_⟩
      apply mul_right_cancel (b := a)
      simpa [word, pow_two] using ha
  induction w with
  | nil => exact ⟨[], by simp [word]⟩
  | cons c w ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := letter c
    exact ⟨u ++ v, by rw [append, hu, hv, word, mul_inv_rev]⟩

theorem positive {a b : Q} (ha : a^2 = 1) (hb : b^5 = 1)
    (generate : Subgroup.closure {a,b} = ⊤) : Function.Surjective (word a b) := by
  intro g
  have hg : g ∈ Subgroup.closure {a,b} := by rw [generate]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem f h =>
    rcases (show f = a ∨ f = b from h) with rfl | rfl
    · exact ⟨[true], by simp [word]⟩
    · exact ⟨[false], by simp [word]⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨u, rfl⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    exact ⟨u ++ v, append a b u v⟩
  | inv _ _ h =>
    obtain ⟨w, rfl⟩ := h
    exact positive_inverse ha hb w

theorem same {a b : Q} (ha : a^2 = 1) (hb : b^5 = 1)
    (kill : ∀ w, word a b w = 1 ↔ flagOf w = 0) (u v : Word) :
    word a b u = word a b v ↔ flagOf u = flagOf v := by
  obtain ⟨z, hz⟩ := positive_inverse ha hb u
  have h₀ : flagOf (z ++ u) = 0 := (kill _).mp (by rw [append, hz, inv_mul_cancel])
  rw [← flag_cancel z, h₀, eq_comm (a := 0), ← kill, append, hz, inv_mul_eq_one]

theorem card {a b : Q} (ha : a^2 = 1) (hb : b^5 = 1)
    (generate : Subgroup.closure {a,b} = ⊤) (kill : ∀ w, word a b w = 1 ↔ flagOf w = 0) :
    Nat.card Q = 60 := by
  choose v hv using flag_surj
  let f := fun i => word a b (v i)
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      simpa only [hv] using (same ha hb kill _ _).mp h
    · intro g
      obtain ⟨w, rfl⟩ := positive ha hb generate g
      exact ⟨flagOf w, (same ha hb kill _ _).mpr (hv _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  exact Nat.card_fin 60

theorem generated_map (a b : L) (h : Subgroup.closure {a,b} = ⊤)
    (q : L →* Q) (onto : Function.Surjective q) : Subgroup.closure {q a,q b} = ⊤ := by
  let J := Subgroup.closure {q a,q b}
  have sub : ⊤ ≤ J.comap q := by
    rw [← h]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases (show g = a ∨ g = b from hg) with rfl | rfl
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply top_unique
  intro x _
  obtain ⟨g, rfl⟩ := onto x
  exact sub (Subgroup.mem_top g)

end Residue

namespace Generators

variable {A B L G : Type*} [CommRing A] [CommRing B] [Group L] [Group G]
  {D : RingData A B} {S : Realization L G A}
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] (T : Generators D S p)

/-- The signed residue image and its canonical projection. -/
def residue (D : RingData A B) (S : Realization L G A) :=
  projective (D.red.mapMatrix.toMonoidHom.comp S.M) (fun a => by
    change (D.red.mapMatrix (S.M a)).det = 1
    rw [← RingHom.map_det, S.det, map_one])

/-- Only residue generation is needed. The ambient lift group can
have additional generators acting trivially on the residue image. -/
def Generated : Prop :=
  Subgroup.closure {(residue D S).q T.r, (residue D S).q T.t} = ⊤

theorem generated (h : Subgroup.closure {T.r,T.t} = ⊤) : T.Generated :=
  Residue.generated_map _ _ h _ (residue D S).onto

def base : Matrices B where
  R := D.red.mapMatrix (S.M T.r)
  T := D.red.mapMatrix (S.M T.t)
  x := D.red (S.M T.t).trace
  e := 0
  golden := T.golden
  square := by simp
  detR := T.pair.det_R
  detT := T.pair.det_T
  trR := T.pair.trace_R
  trT := by rw [add_zero]; exact T.pair.trace_T
  trRT := T.pair.trace_RT

theorem residue_word (w : Word) :
    (residue D S).M (Residue.word T.r T.t w) = T.base.word w :=
  Residue.matrix_word T.base _ _ _ rfl rfl w

theorem residue_relations :
    (residue D S).q T.r ^ 2 = 1 ∧ (residue D S).q T.t ^ 5 = 1 := by
  constructor
  · rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    right
    change D.red.mapMatrix (S.M (T.r^2)) = -1
    rw [T.square_r, map_neg, map_one]
  · rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    right
    change D.red.mapMatrix (S.M (T.t^5)) = -1
    rw [map_pow, map_pow, T.pair.fifth_T]

theorem residue_word_one (w : Word) :
    Residue.word ((residue D S).q T.r) ((residue D S).q T.t) w = 1 ↔ flagOf w = 0 := by
  haveI : Nontrivial B := ⟨2,0,D.odd⟩
  rw [← Residue.map_word, ← Residue.sign_word T.base rfl, ← T.residue_word]
  exact QuotientGroup.eq_one_iff (N := signKernel (residue D S).M) _

/-- Order sixty follows from the integer flag certificate. -/
theorem residue_card (h : T.Generated) :
    Nat.card (L ⧸ signKernel (residue D S).M) = 60 :=
  Residue.card T.residue_relations.1 T.residue_relations.2 h T.residue_word_one

/-- A scalar residue matrix is a common sign, even in the split case. -/
theorem common_sign (h : T.Generated) (a : L) (c : B)
    (ha : D.red.mapMatrix (S.M a) = c • (1 : Mat B)) : c = 1 ∨ c = -1 := by
  haveI : Nontrivial B := ⟨2,0,D.odd⟩
  obtain ⟨w, hw⟩ := Residue.positive T.residue_relations.1 T.residue_relations.2 h
    ((residue D S).q a)
  rw [← Residue.map_word] at hw
  have hw' : ∃ k : B, T.base.word w = k • (1 : Mat B) := by
    rw [← T.residue_word]
    rcases (residue D S).eq_or_neg hw with e | e
    · exact ⟨c, e.trans ha⟩
    · exact ⟨-c, by rw [neg_smul]; exact e.trans (congrArg Neg.neg ha)⟩
  have h₀ := (Residue.scalar_word T.base rfl w).mp hw'
  have hone : (residue D S).q a = 1 := by
    rw [← hw, Residue.map_word]
    exact (T.residue_word_one _).mpr h₀
  have he : D.red.mapMatrix (S.M a) = 1 ∨ D.red.mapMatrix (S.M a) = -1 :=
    (residue D S).signs a hone
  rw [ha] at he
  rcases he with e | e
  · exact .inl (by simpa using congrArg (fun Z : Mat B => Z 0 0) e)
  · exact .inr (by simpa using congrArg (fun Z : Mat B => Z 0 0) e)

/-- Agreement between the common-sign and projective congruence kernels
at every positive depth. No normal-generation assumption is used. -/
theorem projective_level_generated (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (a : L) : S.q a ∈ level D S i ↔ ScalarMod D S i a :=
  mem_iff_scalar D S (D.half_lift (D.two p)) T.square_r hs (T.common_sign h) hi a

theorem projective_level_of_closure (hs : S.q (T.r^2) = 1)
    (h : Subgroup.closure {T.r,T.t} = ⊤) {i : ℕ} (hi : 1 ≤ i) (a : L) :
    S.q a ∈ level D S i ↔ ScalarMod D S i a :=
  T.projective_level_generated hs (T.generated h) hi a

/-- The residual projection has precisely the signed residue kernel.
This statement also applies when the lift group has redundant generators. -/
theorem residue_kernel (hs : S.q (T.r^2) = 1) :
    (level D S 1).comap S.q = signKernel (residue D S).M := by
  ext a
  change S.q a ∈ level D S 1 ↔ D.red.mapMatrix (S.M a) = 1 ∨ D.red.mapMatrix (S.M a) = -1
  have hf (x : A) : D.red x = 0 ↔ ∃ z, x = D.π^1 * z := by rw [pow_one]; exact D.ker _
  have mem (b : L) (hb : D.red.mapMatrix (S.M b) = 1) : S.q b ∈ level D S 1 := by
    obtain ⟨X, hx⟩ := (expansion_iff D D.red hf _).mp hb
    exact ⟨X, b, rfl, hx⟩
  constructor
  · rintro ⟨X,b,hb,hx⟩
    rcases S.eq_or_neg hb.symm with e | e
    · exact .inl (by rw [e, hx.reduce le_rfl])
    · exact .inr (by rw [e, map_neg, hx.reduce le_rfl])
  · rintro (ha | ha)
    · exact mem _ ha
    · have h := mem (T.r^2*a) (by
        rw [map_mul, map_mul, T.square_r, map_neg, map_one, ha, neg_mul_neg, one_mul])
      rwa [map_mul, hs, one_mul] at h

/-- All the factors discarded by the map to the signed residue image
can be taken out before or after passage to the retained group. -/
def residueIso (hs : S.q (T.r^2) = 1) :
    letI := normal D S 1
    (L ⧸ signKernel (residue D S).M) ≃* (G ⧸ level D S 1) := by
  letI := normal D S 1
  let φ := (QuotientGroup.mk' (level D S 1)).comp S.q
  have ker : φ.ker = signKernel (residue D S).M := by
    rw [← T.residue_kernel hs]
    ext a
    exact QuotientGroup.eq_one_iff (S.q a)
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective _).comp S.onto))

theorem residueIso_apply (hs : S.q (T.r^2) = 1) (a : L) :
    letI := normal D S 1
    T.residueIso hs ((residue D S).q a) = QuotientGroup.mk' (level D S 1) (S.q a) := by
  letI := normal D S 1
  rfl

theorem generated_image (hs : S.q (T.r^2) = 1)
    (h : Subgroup.closure {S.q T.r,S.q T.t} = ⊤) : T.Generated := by
  letI := normal D S 1
  let e := T.residueIso hs
  let π := e.symm.toMonoidHom.comp (QuotientGroup.mk' (level D S 1))
  have eq (a : L) : π (S.q a) = (residue D S).q a := by
    change e.symm _ = _
    rw [← T.residueIso_apply hs]
    exact e.symm_apply_apply _
  have g := Residue.generated_map _ _ h π (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))
  rwa [eq, eq] at g

theorem group_card (hs : S.q (T.r^2) = 1) (h : T.Generated) :
    Nat.card G = 60 * p^(6*(D.e-1)) := by
  letI := normal D S 1
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (level D S 1),
    ← Nat.card_congr (T.residueIso hs).toEquiv, T.residue_card h,
    T.level_card hs le_rfl (le_trans (by decide : 1 ≤ 2) D.length)]

theorem quotient_card (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (he : i ≤ D.e) :
    Nat.card (G ⧸ level D S i) = 60 * p^(6*(i-1)) := by
  have hp := (Fact.out : p.Prime).pos
  apply Nat.mul_right_cancel (m := p^(6*(D.e-i))) (by positivity)
  rw [← T.level_card hs hi he, ← Subgroup.card_eq_card_quotient_mul_card_subgroup,
    T.group_card hs h, T.level_card hs hi he, mul_assoc, ← pow_add,
    show 6*(i-1) + 6*(D.e-i) = 6*(D.e-1) by omega]

theorem scalar_iff (hs : S.q (T.r^2) = 1) (h : T.Generated) (a : L) :
    S.q a = 1 ↔ ∃ c : A, S.M a = c • (1 : Mat A) := by
  have e := T.projective_level_generated hs h (le_trans (by decide : 1 ≤ 2) D.length) a
  simpa [last, ScalarMod, D.nil] using e

end Generators

section Projectivization

open FlagTable.Matrices
variable {A B C L G : Type*} [CommRing A] [CommRing B] [CommRing C] [Group L] [Group G]
  (D : RingData A B) (S : Realization L G A) (f : A →+* C)

namespace Realization

def gl : L →* GLTwo C where
  toFun a := Matrix.GeneralLinearGroup.mk'' (f.mapMatrix (S.M a))
    (by rw [← RingHom.map_det, S.det, map_one]; exact isUnit_one)
  map_one' := Units.ext (by change f.mapMatrix (S.M 1) = 1; rw [map_one, map_one])
  map_mul' a b := Units.ext (by
    change f.mapMatrix (S.M (a*b)) = f.mapMatrix (S.M a) * f.mapMatrix (S.M b)
    rw [map_mul, map_mul])

/-- Actual reduction followed by quotienting by the full center of GL₂. -/
def pgl : L →* PGLTwo C :=
  (QuotientGroup.mk' (Subgroup.center (GLTwo C))).comp (S.gl f)

theorem pgl_one (a : L) : S.pgl f a = 1 ↔ ∃ c : C, f.mapMatrix (S.M a) = c • (1 : Mat C) := by
  rw [pgl, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Matrix.GeneralLinearGroup.mem_center_iff_val_eq_scalar]
  have h (c : C) : Matrix.scalar (Fin 2) c = c • (1 : Mat C) := by
    ext j k
    by_cases hj : j = k <;> simp [Matrix.scalar_apply, hj]
  change (∃ c : C, Matrix.scalar (Fin 2) c = f.mapMatrix (S.M a)) ↔ _
  simp only [h, eq_comm (a := f.mapMatrix (S.M a))]

/-- Comparison with the scalar congruence test, even when f is not
surjective. The first diagonal entry lifts the scalar. -/
theorem pgl_scalar {i : ℕ} (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) (a : L) :
    S.pgl f a = 1 ↔ ScalarMod D S i a := by
  have sm (c : A) : f.mapMatrix (c • (1 : Mat A)) = f c • (1 : Mat C) := by
    ext j k
    by_cases hj : j = k <;> simp [hj]
  rw [S.pgl_one]
  constructor
  · rintro ⟨c, hc⟩
    let u := S.M a 0 0
    have hu : f u = c := by
      change f.mapMatrix (S.M a) 0 0 = c
      rw [hc]
      simp
    have hz : f.mapMatrix (S.M a - u • (1 : Mat A)) = 0 := by
      rw [map_sub, hc, sm, hu, sub_self]
    have h (j k : Fin 2) : ∃ z, (S.M a - u • (1 : Mat A)) j k = D.π^i * z :=
      (hf _).mp (congrArg (fun Z : Mat C => Z j k) hz)
    choose y hy using h
    exact ⟨u, Matrix.of y, sub_eq_iff_eq_add'.mp (Matrix.ext fun j k => hy j k)⟩
  · rintro ⟨u, X, hx⟩
    have hz : f.mapMatrix (D.π^i • X) = 0 :=
      Matrix.ext fun j k => (hf _).mpr ⟨X j k, rfl⟩
    exact ⟨f u, by rw [hx, map_add, sm, hz, add_zero]⟩

end Realization

namespace Generators
variable {D S} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] (T : Generators D S p)

theorem pgl_kernel (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    (S.pgl f).ker = (level D S i).comap S.q := by
  ext a
  exact (S.pgl_scalar D f hf a).trans (T.projective_level_generated hs h hi a).symm

/-- Equality of kernels in the two conventions for reduction in the
paper. This includes simultaneous split primes. -/
theorem pgl_sign_kernel (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    (S.pgl f).ker = signKernel (f.mapMatrix.toMonoidHom.comp S.M) := by
  ext a
  constructor
  · rw [T.pgl_kernel f hs h hi hf]
    rintro ⟨X,b,hb,hx⟩
    have e : f.mapMatrix (S.M b) = 1 := (expansion_iff D f hf _).mpr ⟨X, hx⟩
    change f.mapMatrix (S.M a) = 1 ∨ f.mapMatrix (S.M a) = -1
    rcases S.eq_or_neg hb.symm with he | he
    · exact .inl (by rw [he, e])
    · exact .inr (by rw [he, map_neg, e])
  · rw [MonoidHom.mem_ker, S.pgl_one]
    change f.mapMatrix (S.M a) = 1 ∨ f.mapMatrix (S.M a) = -1 → _
    rintro (he | he)
    · exact ⟨1, by rw [he, one_smul]⟩
    · exact ⟨-1, by rw [he, neg_smul, one_smul]⟩

/-- The projective matrix image is the corresponding quotient of G.
The equivalence is induced by the marked lifts. -/
def pglIso (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    letI := normal D S i
    (G ⧸ level D S i) ≃* (S.pgl f).range := by
  letI := normal D S i
  let φ := (QuotientGroup.mk' (level D S i)).comp S.q
  have ker : (S.pgl f).ker = φ.ker := by
    rw [T.pgl_kernel f hs h hi hf]
    ext a
    exact (QuotientGroup.eq_one_iff (N := level D S i) (S.q a)).symm
  exact (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective _).comp S.onto)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivRange (S.pgl f)))

theorem pglIso_apply (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) (a : L) :
    letI := normal D S i
    (T.pglIso f hs h hi hf (QuotientGroup.mk' (level D S i) (S.q a))).val = S.pgl f a := by
  letI := normal D S i
  let φ := (QuotientGroup.mk' (level D S i)).comp S.q
  let e := QuotientGroup.quotientKerEquivOfSurjective φ
    ((QuotientGroup.mk'_surjective _).comp S.onto)
  have he : e.symm (QuotientGroup.mk' (level D S i) (S.q a)) = QuotientGroup.mk' φ.ker a :=
    e.symm_apply_apply (QuotientGroup.mk' φ.ker a)
  unfold pglIso
  rw [MulEquiv.trans_apply, he]
  rfl

theorem pgl_card (hs : S.q (T.r^2) = 1) (h : T.Generated)
    {i : ℕ} (hi : 1 ≤ i) (he : i ≤ D.e) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    Nat.card (S.pgl f).range = 60 * p^(6*(i-1)) := by
  letI := normal D S i
  rw [← Nat.card_congr (T.pglIso f hs h hi hf).toEquiv]
  exact T.quotient_card hs h hi he

/-- The order computation after division by *all* scalar matrices. -/
theorem pgl_orders (hs : S.q (T.r^2) = 1) (h : T.Generated)
    (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z) :
    orderOf (S.pgl f T.r) = 2 ∧ orderOf (S.pgl f (T.r*T.t)) = 3 ∧
      orderOf (S.pgl f T.t) = 5*p := by
  letI := normal D S 2
  let e := T.pglIso f hs h (by decide : 1 ≤ 2) hf
  let ρ := (S.pgl f).range.subtype.comp
    (e.toMonoidHom.comp (QuotientGroup.mk' (level D S 2)))
  have eq (a : L) : ρ (S.q a) = S.pgl f a := T.pglIso_apply f hs h (by decide) hf a
  have ker : ρ.ker = level D S 2 := by
    ext g
    obtain ⟨a, rfl⟩ := S.onto g
    rw [MonoidHom.mem_ker, eq, ← MonoidHom.mem_ker, T.pgl_kernel f hs h (by decide) hf]
    rfl
  simpa only [eq] using T.orders hs ρ ker

end Generators

/-- With the canonical common-sign quotient the only group hypothesis
is generation by the marked lifts. -/
theorem projective_levels {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]
    (M : L →* Mat A) (hd : ∀ a, (M a).det = 1) (T : Generators D (projective M hd) p)
    (hg : Subgroup.closure {T.r,T.t} = ⊤)
    {i : ℕ} (hi : 1 ≤ i) (he : i ≤ D.e) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^i * z) :
    ((projective M hd).pgl f).ker = signKernel (f.mapMatrix.toMonoidHom.comp M) ∧
    Nat.card ((projective M hd).pgl f).range = 60 * p^(6*(i-1)) := by
  have hs := (projective_sign M hd _).mpr (.inr T.square_r)
  exact ⟨T.pgl_sign_kernel f hs (T.generated hg) hi hf, T.pgl_card f hs (T.generated hg) hi he hf⟩

end Projectivization
end
end FourteenCovers.Congruence

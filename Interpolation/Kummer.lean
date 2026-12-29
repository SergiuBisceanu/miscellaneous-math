import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic

/-!
# The polynomial in the first cyclotomic chart

We write `l` for ζ − 1. Geometric sums define all the root labels without
division. The resulting product is integral over the original coefficient ring.
-/

noncomputable section

namespace Interpolation.Kummer

open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The integral representative of ((1 + l)^i − 1) / l. -/
def label (l : R) (i : ℕ) : R := ∑ j ∈ range i, (1 + l) ^ j

lemma mul_label (l : R) (i : ℕ) :
    l * label l i = (1 + l) ^ i - 1 := by
  simpa only [add_sub_cancel_left, label] using mul_geom_sum (1 + l) i

lemma map_label (f : R →+* S) {l : R} (hl : f l = 0) (i : ℕ) :
    f (label l i) = (i : S) := by
  simp [label, hl]

/-- The integral normalized Kummer polynomial. -/
def normalized (l : R) (p : ℕ) : R[X] :=
  ∏ i ∈ range p, (X - C (label l i))

theorem monic_normalized (l : R) (p : ℕ) : (normalized l p).Monic :=
  monic_prod_X_sub_C (label l) (range p)

theorem natDegree_normalized [Nontrivial R] (l : R) (p : ℕ) :
    (normalized l p).natDegree = p := by
  simp [normalized]

variable {p : ℕ} [hp : Fact p.Prime] {l : R}

/-- The product indeed divides out exactly the required constant factor. -/
theorem clear_denominator [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1) :
    C l ^ p * normalized l p = (1 + C l * X) ^ p - 1 := by
  have hζ : IsPrimitiveRoot (1 + l) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hz (by simpa using hl))
  have h := congrArg (fun P : R[X] => P.comp (1 + C l * X))
    (X_pow_sub_C_eq_prod hζ hp.out.pos (one_pow p))
  simp only [sub_comp, pow_comp, X_comp, C_comp, C_1, one_comp, Polynomial.prod_comp, mul_one] at h
  have hprod : C l ^ p = ∏ _i ∈ range p, C l := by rw [prod_const, card_range]
  rw [h, normalized, hprod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sub, ← C_mul, mul_label, C_sub, C_1]
  ring

private theorem prime_product :
    (∏ i ∈ range p, (X - C (i : ZMod p))) = (X ^ p - X : (ZMod p)[X]) := by
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp.out.one_lt
  have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, ← card_def, card_univ, ZMod.card,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt]
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at h
  change (∏ i : ZMod p, (X - C i)) = _ at h
  refine Eq.trans ?_ h
  exact prod_nbij' (fun i : ℕ => (i : ZMod p)) ZMod.val
    (fun _ _ => mem_univ _) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp hi))
    (fun i _ => ZMod.natCast_zmod_val i) (fun _ _ => rfl)

/-- The special fibre is Artin–Schreier over every characteristic-p ring. -/
theorem special_fibre [CharP S p] (f : R →+* S) (hl : f l = 0) :
    (normalized l p).map f = X ^ p - X := by
  have h := congrArg (Polynomial.map (ZMod.castHom (m := p) (n := p) dvd_rfl S))
    (prime_product (p := p))
  simpa only [normalized, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, map_label f hl,
    Polynomial.map_pow, Polynomial.map_natCast, _root_.map_natCast] using h

/-- The factor left after dividing p by l^(p−1) is the linear coefficient. -/
theorem linear_coefficient [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1) :
    l ^ (p - 1) * (normalized l p).coeff 1 = (p : R) := by
  have h := congrArg (fun P : R[X] => (derivative P).eval 0) (clear_denominator hl hz)
  have he : (derivative (normalized l p)).eval 0 = (normalized l p).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  simp only [← C_pow, derivative_C_mul, derivative_sub, derivative_pow, derivative_add,
    derivative_one, derivative_X, zero_add, sub_zero, mul_one, eval_mul, eval_C,
    eval_pow, eval_add, eval_one, eval_X, mul_zero, add_zero, one_pow, he] at h
  apply mul_right_cancel₀ hl
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  exact h

theorem linear_special_fibre [CharP S p] (f : R →+* S) (hl : f l = 0) :
    f ((normalized l p).coeff 1) = -1 := by
  rw [← coeff_map, special_fibre f hl, coeff_sub, coeff_X_pow, if_neg hp.out.one_lt.ne,
    coeff_X_one, zero_sub]

/-- Every nonzero kernel label is a unit already in the original ring. -/
theorem label_isUnit [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    {i : ℕ} (hi : 0 < i) (hip : i < p) : IsUnit (label l i) := by
  have hζ : IsPrimitiveRoot (1 + l) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hz (by simpa using hl))
  have hc : i.Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)).symm
  obtain ⟨j, _, hj⟩ := (hζ.pow_of_coprime i hc).eq_pow_of_pow_eq_one hz
  refine isUnit_of_mul_eq_one _ (∑ k ∈ range j, ((1 + l) ^ i) ^ k) ?_
  apply mul_left_cancel₀ hl
  rw [← mul_assoc, mul_label, mul_geom_sum, hj, add_sub_cancel_left, mul_one]

private theorem linear_product (l : R) (n : ℕ) :
    (normalized l (n+1)).coeff 1 = ∏ i ∈ range n, -label l (i+1) := by
  have h0 : label l 0 = 0 := by simp [label]
  rw [normalized, prod_range_succ', h0, C_0, sub_zero, coeff_mul_X _ 0,
    coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]

/-- The factor left after dividing p by l^(p−1) is a unit. -/
theorem linear_isUnit [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1) :
    IsUnit ((normalized l p).coeff 1) := by
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  rw [← he, linear_product]
  apply prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
  intro i hi
  exact (label_isUnit hl hz (Nat.succ_pos i) (he ▸ Nat.succ_lt_succ (mem_range.mp hi))).neg

/-- The derivative on the multiplicative chart. -/
theorem derivative_normalized [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1) :
    derivative (normalized l p) =
      C ((normalized l p).coeff 1) * (1 + C l * X) ^ (p - 1) := by
  have h := congrArg (fun P : R[X] => derivative P) (clear_denominator hl hz)
  simp only [← C_pow, derivative_C_mul, derivative_sub, derivative_pow, derivative_add,
    derivative_one, derivative_X, zero_add, sub_zero, mul_one] at h
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero p hl))
  rw [h, ← linear_coefficient hl hz, C_mul, C_pow, C_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hp.out.pos, pow_succ]
  ring

/-- The derivative stays invertible on the chart after arbitrary base change. -/
theorem derivative_isUnit [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (x : S) (hx : IsUnit (1 + f l * x)) :
    IsUnit ((derivative (normalized l p)).eval₂ f x) := by
  rw [derivative_normalized hl hz, eval₂_mul, eval₂_C, eval₂_pow, eval₂_add,
    eval₂_one, eval₂_mul, eval₂_C, eval₂_X]
  exact ((linear_isUnit hl hz).map f).mul (hx.pow _)

/-- An integral version of p / l^(p−1) ≡ −1, valid also at p = 2. -/
theorem ramification [IsDomain R] [CharP S p] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (hf : f l = 0) :
    ∃ u : R, IsUnit u ∧ l ^ (p - 1) * u = (p : R) ∧ f u = -1 :=
  ⟨(normalized l p).coeff 1, linear_isUnit hl hz, linear_coefficient hl hz, linear_special_fibre f hf⟩

/-- The multiplicative coordinate written in terms of the normalized one. -/
theorem chart [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (x : S) :
    1 + f l ^ p * (normalized l p).eval₂ f x = (1 + f l * x) ^ p := by
  have h := congrArg (fun P : R[X] => P.eval₂ f x) (clear_denominator hl hz)
  simp only [eval₂_mul, eval₂_pow, eval₂_C, eval₂_sub, eval₂_add, eval₂_one, eval₂_X] at h
  rw [h, add_sub_cancel]

/-- Group law in the coordinate t for which the multiplicative coordinate is 1 + l*t. -/
def law (l x y : R) : R := x + y + l * x * y

lemma law_spec (l x y : R) :
    1 + l * law l x y = (1 + l * x) * (1 + l * y) := by
  unfold law
  ring

lemma map_law (f : R →+* S) (l x y : R) :
    f (law l x y) = law (f l) (f x) (f y) := by
  simp [law]

private theorem law_domain [IsDomain R] [IsDomain S] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (hf : f l ≠ 0) (x y : S) :
    (normalized l p).eval₂ f (law (f l) x y) =
      law (f l ^ p) ((normalized l p).eval₂ f x) ((normalized l p).eval₂ f y) := by
  apply mul_left_cancel₀ (pow_ne_zero p hf)
  apply add_left_cancel (a := (1 : S))
  rw [chart hl hz, law_spec, mul_pow, law_spec, chart hl hz, chart hl hz]

/-- The homomorphism identity holds under arbitrary base change. We first prove
it at two independent indeterminates, so cancellation is only done in a domain. -/
theorem group_law [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (x y : S) :
    (normalized l p).eval₂ f (law (f l) x y) =
      law (f l ^ p) ((normalized l p).eval₂ f x) ((normalized l p).eval₂ f y) := by
  let u : R →+* R[X][X] := C.comp C
  let e : R[X][X] →+* S := eval₂RingHom (eval₂RingHom f x) y
  have eu (r : R) : e (u r) = f r := by
    change eval₂ (eval₂RingHom f x) y (C (C r)) = _
    rw [eval₂_C]
    exact eval₂_C f x
  have hu : e.comp u = f := RingHom.ext eu
  have ex : e (C X) = x := by
    change eval₂ (eval₂RingHom f x) y (C X) = _
    rw [eval₂_C]
    exact eval₂_X f x
  have ey : e X = y := eval₂_X (eval₂RingHom f x) y
  have h := congrArg e (law_domain hl hz u (C_ne_zero.mpr (C_ne_zero.mpr hl)) (C X) X)
  simpa only [hom_eval₂, hu, map_law, _root_.map_pow, eu, ex, ey] using h

/-- All roots over any domain are accounted for by the integral labels. -/
theorem kernel [IsDomain S] (f : R →+* S) (l : R) (n : ℕ) (x : S) :
    (normalized l n).eval₂ f x = 0 ↔ ∃ i < n, x = f (label l i) := by
  simp only [normalized, eval₂_finset_prod, eval₂_sub, eval₂_X, eval₂_C, prod_eq_zero_iff,
    mem_range, sub_eq_zero]

/-- Distinct labels remain distinct even after arbitrary nonzero base change. -/
theorem label_injective [IsDomain R] [Nontrivial S] (hl : l ≠ 0)
    (hz : (1 + l) ^ p = 1) (f : R →+* S) :
    Function.Injective (fun i : Fin p => f (label l i.val)) := by
  have hζ : IsPrimitiveRoot (1 + l) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hz (by simpa using hl))
  have aux (i j : Fin p) (hij : i < j) : f (label l i.val) ≠ f (label l j.val) := by
    have hu := label_isUnit hl hz (Nat.sub_pos_of_lt hij)
      (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)
    have hdiff : label l j.val - label l i.val =
        (1 + l) ^ i.val * label l (j.val - i.val) := by
      apply mul_left_cancel₀ hl
      rw [mul_sub, mul_label, mul_label, mul_left_comm, mul_label, mul_sub, ← pow_add,
        Nat.add_sub_of_le hij.le]
      ring
    have hn := ((((hζ.isUnit hp.out.ne_zero).pow i.val).mul hu).map f).ne_zero
    rw [← hdiff, _root_.map_sub] at hn
    exact (sub_ne_zero.mp hn).symm
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (aux i j hij h).elim
  · exact hij
  · exact (aux j i hij h.symm).elim

/-- The kernel labels add according to the cyclic group law. -/
theorem label_add [IsDomain R] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (i j : Fin p) :
    label l (i + j).val = law l (label l i.val) (label l j.val) := by
  have ho : orderOf (1 + l) = p := orderOf_eq_prime hz (by simpa using hl)
  have he := pow_mod_orderOf (1 + l) (i.val + j.val)
  rw [ho] at he
  apply mul_left_cancel₀ hl
  apply add_left_cancel (a := (1 : R))
  rw [law_spec, mul_label, mul_label, mul_label, add_sub_cancel, add_sub_cancel,
    add_sub_cancel, Fin.val_add, he, pow_add]

lemma law_injective {x : R} (hx : IsUnit (1 + l * x)) :
    Function.Injective (law l x) := by
  intro a b h
  apply hx.mul_left_cancel
  unfold law at h
  linear_combination h

/-- On domain-valued points of the chart, every nonempty fibre is a torsor
for the cyclic kernel. This describes fibres through a given point x. -/
theorem fibre_torsor [IsDomain R] [IsDomain S] (hl : l ≠ 0) (hz : (1 + l) ^ p = 1)
    (f : R →+* S) (x y : S) (hx : IsUnit (1 + f l * x)) :
    (normalized l p).eval₂ f y = (normalized l p).eval₂ f x ↔
      ∃! i : Fin p, y = law (f l) x (f (label l i.val)) := by
  constructor
  · obtain ⟨v, hv⟩ := hx.exists_right_inv
    let z := v * (y - x)
    have hy : y = law (f l) x z := by
      unfold law z
      linear_combination (x - y) * hv
    have hu : IsUnit (1 + f l ^ p * (normalized l p).eval₂ f x) := by
      rw [chart hl hz]
      exact hx.pow _
    intro he
    have hz0 : (normalized l p).eval₂ f z = 0 := by
      rw [hy, group_law hl hz] at he
      apply law_injective hu
      exact he.trans (by simp [law])
    obtain ⟨i, hi, hi'⟩ := (kernel f l p z).mp hz0
    refine ⟨⟨i, hi⟩, hy.trans (by rw [hi']), ?_⟩
    intro j hj
    apply label_injective hl hz f
    apply law_injective hx
    exact hj.symm.trans (hy.trans (by rw [hi']))
  · rintro ⟨i, hi, _⟩
    have h0 := (kernel f l p (f (label l i.val))).mpr ⟨i.val, i.isLt, rfl⟩
    rw [hi, group_law hl hz, h0]
    simp [law]

end Interpolation.Kummer

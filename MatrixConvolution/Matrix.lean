import MatrixConvolution.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Basic

/-! Ordinary matrices for the finite convolution. The vertical algebra is
represented on the basis of all squares by left multiplication. -/
noncomputable section
namespace MatrixConvolution.Plane
open Classical

variable {X H V O K : Type} {m n : ℕ}

namespace Matrices
/-- Nonempty, ordered product with the indicated order of multiplication. -/
def ordered {R : Type} [Mul R] {l : ℕ} : Line l R → R :=
  Nat.rec (motive := fun k => Line k R → R) (fun f => f 0)
    (fun k g f => g (fun i => f i.castSucc) * f (Fin.last (k+1))) l

theorem ordered_succ {R : Type} [Mul R] (f : Line (m+1) R) :
    ordered f = ordered (fun i => f i.castSucc) * f (Fin.last (m+1)) := rfl

variable [Field K]
theorem expand {R A : Type} [Semiring R] [Algebra K R] [Fintype A]
    (weight : Line m (A → K)) (p : A → R) :
    ordered (fun i => ∑ x, weight i x • p x) =
    ∑ r : Line m A, (∏ i, weight i (r i)) • ordered (fun i => p (r i)) := by
  induction m with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) A).symm]
    simp [ordered, Equiv.funUnique]
  | succ m ih =>
    rw [ordered_succ, ih (fun i => weight i.castSucc), Finset.mul_sum,
      ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+2) => A)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_castSucc (n := m+1), ordered_succ]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      smul_mul_assoc, mul_smul_comm, mul_smul]
    exact smul_comm _ _ _

variable (D : Plane X H V O)
def headPath (r : D.Row n) : D.Objects n :=
  ⟨D.v.s ∘ r.val, fun j => D.top.path (r.property j)⟩
def footPath (r : D.Row n) : D.Objects n :=
  ⟨D.v.t ∘ r.val, fun j => D.bot.path (r.property j)⟩
def letter (r : D.Row n) := D.h.scan r.val (Fin.last n)

variable (K)
/-- Matrix of left multiplication by the point mass at x. -/
def delta (x : X) : Matrix X X K := Matrix.of fun z y =>
  if D.v.t x = D.v.s y then if D.v.mul x y = z then 1 else 0 else 0

def cell (t b : D.Objects n) (x : X) :
    Matrix (D.Objects n) (D.Objects n) (Matrix X X K) :=
  Matrix.of fun u v => if u = t then if v = b then delta K D x else 0 else 0

variable {K} [Fintype X] [Fintype H] (L : D.Vertical)
omit [Fintype X] [Fintype H] in
/-- The regular zero-one matrix of the vertical inverse is the transpose
of the matrix of the original square. -/
theorem delta_transpose (x : X) :
    (delta K D x).transpose = delta K D (L.rev x) := by
  apply Matrix.ext
  intro y z
  have fit : (D.v.t x = D.v.s y ∧ D.v.mul x y = z) ↔
      (D.v.t (L.rev x) = D.v.s z ∧ D.v.mul (L.rev x) z = y) := by
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨(L.revBottom x).trans (D.v.src h).symm, ?_⟩
      rw [← L.assoc (L.revBottom x) h, L.leftInv, h, L.unit.left]
    · rintro ⟨h, rfl⟩
      refine ⟨(L.revTop x).symm.trans (D.v.src h).symm, ?_⟩
      rw [← L.assoc (L.revTop x).symm h, L.rightInv, ← L.revBottom x, h, L.unit.left]
  simp only [Matrix.transpose_apply, delta, Matrix.of_apply, ← ite_and, fit]

omit [Fintype H] in
include L in
theorem delta_mul (x y : X) (h : D.v.t x = D.v.s y) :
    delta K D x * delta K D y = delta K D (D.v.mul x y) := by
  ext z r
  rw [Matrix.mul_apply]
  by_cases hr : D.v.t y = D.v.s r
  · rw [Finset.sum_eq_single (D.v.mul y r)]
    · simp [delta, D.v.src hr, D.v.tgt h, h, hr, L.assoc h hr]
    · intro p _ hp
      simp [delta, hr, Ne.symm hp]
    · simp
  · simp [delta, D.v.tgt h, hr]

include L in
theorem cell_mul (t b u v : D.Objects n) (x y : X) (h : b = u → D.v.t x = D.v.s y) :
    cell K D t b x * cell K D u v y =
      if b = u then cell K D t v (D.v.mul x y) else 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · by_cases e : b = u
    · by_cases hi : i = t <;> by_cases hj : j = v <;>
        simp [cell, e, hi, hj, delta_mul D L x y (h e)]
    · simp [cell, e]
  · intro p _ hp
    simp [cell, hp]
  · simp

section Rows
omit [Fintype X] [Fintype H]

abbrev initialRows (r : Line (m+1) (D.Row n)) : Line m (D.Row n) := fun i => r i.castSucc
def packedRow (r : Line m (D.Row n)) := D.v.scan (letter D ∘ r) (Fin.last m)
def matched (r : Line m (D.Row n)) := ∀ i : Fin m,
    footPath D (r i.castSucc) = headPath D (r i.succ)
theorem matched_iff (r : Line m (D.Row n)) : matched D r ↔ D.fit (D.asGrid r) := by
  rw [← D.canStack_iff]
  exact ⟨fun h i => congrArg Subtype.val (h i), fun h i => Subtype.ext (h i)⟩

theorem packedRow_succ (r : Line (m+1) (D.Row n)) :
    packedRow D r = D.v.mul (packedRow D (initialRows D r)) (letter D (r (Fin.last _))) := by
  have aux (i : Fin (m+1)) :
      D.v.scan (letter D ∘ r) i.castSucc = D.v.scan (letter D ∘ initialRows D r) i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [show i.succ.castSucc = i.castSucc.succ by rfl, Axis.scan_succ, ih, Axis.scan_succ]
      rfl
  unfold packedRow
  rw [show Fin.last (m+1) = (Fin.last m).succ by rfl, Axis.scan_succ, aux]
  rfl

theorem matched_succ (r : Line (m+1) (D.Row n)) :
    matched D r ↔ matched D (initialRows D r) ∧
       footPath D (r (Fin.last m).castSucc) = headPath D (r (Fin.last (m+1))) := by
  constructor
  · intro h
    exact ⟨fun i => h i.castSucc, h (Fin.last m)⟩
  · rintro ⟨h,hh⟩ i
    cases i using Fin.lastCases with
    | last => exact hh
    | cast i => exact h i

theorem letter_join {r s : D.Row n} (e : footPath D r = headPath D s) :
    D.v.t (letter D r) = D.v.s (letter D s) := by
  exact (congrFun (D.bot.mapScan r.property) _).trans
    ((congrArg (fun x => D.hor.scan x (Fin.last n)) (congrArg Subtype.val e)).trans
      (congrFun (D.top.mapScan s.property) _).symm)
end Rows

include L in
theorem stack (r : Line m (D.Row n)) :
    ordered (fun i => cell K D (headPath D (r i)) (footPath D (r i)) (letter D (r i))) =
      if matched D r then
        cell K D (headPath D (r 0)) (footPath D (r (Fin.last m))) (packedRow D r)
      else 0 := by
  induction m with
  | zero =>
    rw [if_pos (show matched D r from fun i => Fin.elim0 i)]
    rfl
  | succ m ih =>
    rw [ordered_succ, ih (initialRows D r), matched_succ]
    by_cases h : matched D (initialRows D r)
    · rw [if_pos h, cell_mul D L]
      · simp only [h, true_and, packedRow_succ]
        rfl
      · intro e
        have hp : D.v.Path (letter D ∘ initialRows D r) := fun i => letter_join D (h i)
        exact (Axis.tail hp _).trans (letter_join D e)
    · simp [h]

/-- The coefficient of the regular matrix at w, obtained by applying it
to the unit at the terminal edge of w, then reading row w. -/
def coeff (w : X) (M : Matrix X X K) : K := M w (L.unit.id (D.v.t w))

omit [Fintype X] [Fintype H] in
theorem delta_coeff (x w : X) :
    coeff D L w (delta K D x) = if x = w then 1 else 0 := by
  by_cases e : D.v.t x = D.v.t w
  · have hh : D.v.mul x (L.unit.id (D.v.t w)) = x := by rw [← e, L.unit.right]
    simp [coeff, delta, L.unTop, e, hh]
  · have h : x ≠ w := fun p => e (congrArg _ p)
    simp [coeff, delta, L.unTop, e, h]

/-- Summing all entries. -/
def allEntries {I : Type} [Fintype I] (M : Matrix I I (Matrix X X K)) :=
    ∑ i, ∑ j, M i j

omit [Fintype X] in
theorem cell_total (t b : D.Objects n) (x : X) :
    allEntries (cell K D t b x) = delta K D x := by
  simp [allEntries, cell]

/-- Ordinary matrix indexed by horizontal paths, with entries represented
on the space with basis X. -/
def rowMatrix (f : Grid m n (X → K)) (i : Fin (m+1)) :=
  ∑ r : D.Row n, D.rowWeight f i r •
    cell K D (headPath D r) (footPath D r) (letter D r)

omit [Fintype X] [Fintype H] in
theorem allEntries_sum {I J : Type} [Fintype I] [Fintype J] (f : J → Matrix I I (Matrix X X K)) :
    allEntries (∑ j, f j) = ∑ j, allEntries (f j) := by
  simp only [allEntries, Matrix.sum_apply]
  rw [Finset.sum_comm (f := fun j i => ∑ k, f j i k)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype X] [Fintype H] in
theorem allEntries_smul {I : Type} [Fintype I] (c : K) (z : Matrix I I (Matrix X X K)) :
    allEntries (c • z) = c • allEntries z := by
  simp [allEntries, Finset.smul_sum]

omit [Fintype X] [Fintype H] in
theorem coeff_sum {J : Type} [Fintype J] (w : X) (z : J → Matrix X X K) :
    coeff D L w (∑ j, z j) = ∑ j, coeff D L w (z j) := by
  simp only [coeff, Matrix.sum_apply]

omit [Fintype H] in
/-- Coefficients recover all functions in the regular representation. -/
theorem faithful (w : X) (g : X → K) :
    coeff D L w (∑ x, g x • delta K D x) = g w := by
  rw [coeff_sum]
  have hs (x : X) : coeff D L w (g x • delta K D x) =
      g x * coeff D L w (delta K D x) := rfl
  simp [hs, delta_coeff]

theorem matrix_formula (f : Grid m n (X → K)) (w : X) :
    coeff D L w (allEntries (ordered (rowMatrix D f))) = D.brownSum f w := by
  unfold rowMatrix brownSum
  rw [expand (D.rowWeight f)
    (fun r => cell K D (headPath D r) (footPath D r) (letter D r)), allEntries_sum, coeff_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [stack D L, allEntries_smul]
  by_cases h : matched D r
  · have hh : packedRow D r = D.pack (D.asGrid r) (Fin.last m) (Fin.last n) :=
      D.full_composite r ((matched_iff D r).mp h)
    rw [if_pos h, cell_total, ← matched_iff, ← hh]
    simp only [h, true_and, coeff, Matrix.smul_apply, smul_eq_mul]
    rw [← delta_coeff D L]
    rfl
  · rw [if_neg h, ← matched_iff]
    simp [h, allEntries, coeff]

omit [Fintype H] in
/-- The basis product on incompatible squares vanishes. -/
theorem delta_mul_zero (x y : X) (h : D.v.t x ≠ D.v.s y) :
    delta K D x * delta K D y = 0 := by
  ext z r
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hr : D.v.t y = D.v.s r
  · by_cases eq : D.v.mul y r = j
    · subst j
      simp [delta, D.v.src hr, h]
    · simp [delta, eq]
  · simp [delta, hr]

omit [Fintype H] in
/-- Row formula, with the sum restricted to the specified two paths. -/
theorem rowMatrix_entry (f : Grid m n (X → K)) (i : Fin (m + 1)) (t b : D.Objects n) :
    rowMatrix D f i t b = ∑ r : D.Row n,
      if headPath D r = t ∧ footPath D r = b then
        D.rowWeight f i r • delta K D (letter D r) else 0 := by
  rw [rowMatrix, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases a : headPath D r = t <;> by_cases c : footPath D r = b <;>
    simp [cell, a, c, eq_comm (a := t), eq_comm (a := b)]

/-- Column of ones, each represented by the identity of the regular space. -/
def ones (I : Type) (R : Type) [One R] : Matrix I Unit R := Matrix.of fun _ _ => 1

omit [Fintype H] in
theorem sandwich {I : Type} [Fintype I] (M : Matrix I I (Matrix X X K)) :
    ((ones I (Matrix X X K)).transpose * M * ones I (Matrix X X K)) () () =
      allEntries M := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ones, Matrix.of_apply, one_mul, mul_one,
    allEntries]
  exact Finset.sum_comm

/-- Literal sandwich form of the matrix convolution, evaluated at w. -/
theorem matrix_sandwich (f : Grid m n (X → K)) (w : X) :
    let e := ones (D.Objects n) (Matrix X X K)
    coeff D L w ((e.transpose * ordered (rowMatrix D f) * e) () ()) = D.brownSum f w := by
  dsimp only
  rw [sandwich, matrix_formula]

end Matrices
end MatrixConvolution.Plane

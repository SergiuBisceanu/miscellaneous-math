import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Fin.Basic

/-!
# Triangular coordinates for negative representatives

Order the finitely many root coordinates by increasing height. In each
coordinate one can split an element of W uniquely into a chosen negative
representative and a positive part. The product in the full group may
include correction terms in strictly earlier coordinates. Subtracting
these terms successively gives a two-sided inverse to multiplication,
without any closure assumption on the negative representatives.
-/

namespace FrobeniusBoundary.Digits

open Function

variable {n : ℕ} {W : Type*} [AddCommGroup W]
    {N P : Fin n → Type*}

/-- The two vectors of coordinates, with the digit sets allowed to vary. -/
abbrev Vectors (N P : Fin n → Type*) := ((i : Fin n) → N i) × ((i : Fin n) → P i)

/-- The only condition on the correction term is dependence on earlier
coordinates of both factors. In particular it need not be additive. -/
structure Triangular (W : Type*) [AddCommGroup W] (N P : Fin n → Type*) where
  neg : ∀ i, N i → W
  pos : ∀ i, P i → W
  digit : ∀ i, N i × P i ≃ W
  digit_add : ∀ i x y, digit i (x, y) = neg i x + pos i y
  correction : Vectors N P → Fin n → W
  earlier : ∀ x y i, (∀ j, j < i → x.1 j = y.1 j ∧ x.2 j = y.2 j) →
    correction x i = correction y i

namespace Triangular

variable (T : Triangular W N P)

/-- Product in root coordinates. -/
def assemble (x : Vectors N P) (i : Fin n) : W :=
  T.digit i (x.1 i, x.2 i) + T.correction x i

theorem assemble_apply (x : Vectors N P) (i : Fin n) :
    T.assemble x i = T.neg i (x.1 i) + T.pos i (x.2 i) + T.correction x i := by
  rw [assemble, T.digit_add]

/-- At the next coordinate, first subtract the known correction,
then split the remaining digit. -/
def step (w : Fin n → W) (x : Vectors N P) (i : Fin n) : Vectors N P :=
  let d := (T.digit i).symm (w i - T.correction x i)
  (update x.1 i d.1, update x.2 i d.2)

theorem step_other (w : Fin n → W) (x : Vectors N P) {i j : Fin n} (h : j ≠ i) :
    (T.step w x i).1 j = x.1 j ∧ (T.step w x i).2 j = x.2 j :=
  ⟨update_of_ne h _ _, update_of_ne h _ _⟩

theorem step_correction (w : Fin n → W) (x : Vectors N P) {i j : Fin n} (h : j ≤ i) :
    T.correction (T.step w x i) j = T.correction x j :=
  T.earlier _ _ _ (fun _ hk => T.step_other w x (lt_of_lt_of_le hk h).ne)

theorem step_current (w : Fin n → W) (x : Vectors N P) (i : Fin n) :
    T.assemble (T.step w x i) i = w i := by
  rw [assemble, T.step_correction w x le_rfl]
  simp [step]

theorem step_preserves (w : Fin n → W) (x : Vectors N P) {i j : Fin n} (h : j < i) :
    T.assemble (T.step w x i) j = T.assemble x j := by
  obtain ⟨h₁, h₂⟩ := T.step_other w x h.ne
  rw [assemble, assemble, h₁, h₂, T.step_correction w x h.le]

/-- The first k coordinates are solved, starting with the splitting of
zero as an arbitrary initial vector. -/
def solvePrefix (w : Fin n → W) : ℕ → Vectors N P
  | 0 => (fun i => ((T.digit i).symm 0).1, fun i => ((T.digit i).symm 0).2)
  | k + 1 =>
    let x := solvePrefix w k
    if h : k < n then T.step w x ⟨k, h⟩ else x

theorem solvePrefix_spec (w : Fin n → W) (k : ℕ) :
    ∀ j : Fin n, j.val < k → T.assemble (T.solvePrefix w k) j = w j := by
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    intro j h
    rw [solvePrefix]
    split
    next hk =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | hj
      · rw [T.step_preserves w _ (show j < (⟨k, hk⟩ : Fin n) from hj)]
        exact ih j hj
      · have he : j = (⟨k, hk⟩ : Fin n) := Fin.ext hj
        rw [he, T.step_current]
    next hk => exact ih j (by omega)

def split (w : Fin n → W) := T.solvePrefix w n

theorem assemble_split (w : Fin n → W) : T.assemble (T.split w) = w :=
  funext fun j => T.solvePrefix_spec w n j j.isLt

/-- Recovering earlier digits never requires a later input. -/
theorem prefix_unique (x y : Vectors N P) (k : ℕ)
    (h : ∀ i : Fin n, i.val < k → T.assemble x i = T.assemble y i) :
    ∀ i : Fin n, i.val < k → x.1 i = y.1 i ∧ x.2 i = y.2 i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have prev := ih (fun j hj => h j (by omega))
    have hc := T.earlier x y i (fun j hj => prev j (by omega))
    have he := h i hi
    rw [assemble, assemble, hc] at he
    exact Prod.mk.inj ((T.digit i).injective (add_right_cancel he))

theorem assemble_injective : Injective T.assemble := by
  intro x y he
  have h := T.prefix_unique x y n (fun i _ => congrFun he i)
  exact Prod.ext (funext fun i => (h i i.isLt).1) (funext fun i => (h i i.isLt).2)

theorem split_assemble (x : Vectors N P) : T.split (T.assemble x) = x :=
  T.assemble_injective (T.assemble_split _)

/-- The triangular product is an equivalence with the explicit recursive inverse. -/
def equiv : Vectors N P ≃ (Fin n → W) where
  toFun := T.assemble
  invFun := T.split
  left_inv := T.split_assemble
  right_inv := T.assemble_split

theorem exists_unique (w : Fin n → W) : ∃! x : Vectors N P, T.assemble x = w :=
  ⟨T.split w, T.assemble_split w,
    fun _ h => T.assemble_injective (h.trans (T.assemble_split w).symm)⟩

end Triangular

variable {G : Type*} [Group G] {K : Subgroup G} {T : Triangular W N P}

/-- A realization of the triangular product, with K the subgroup of
positive factors. No group structure on the negative digit sets is used. -/
structure Chart (T : Triangular W N P) (K : Subgroup G) where
  coord : G → Fin n → W
  faithful : Injective coord
  negative : ((i : Fin n) → N i) → G
  positive : ((i : Fin n) → P i) → K
  onto : Surjective positive
  product : ∀ x y, coord (negative x * (positive y : G)) = T.assemble (x, y)

namespace Chart

variable (C : Chart T K)

/-- The digits of the canonical representative. -/
def digits (g : G) := (T.split (C.coord g)).1

/-- The factor on the right, with values in the positive subgroup. -/
def tail (g : G) := C.positive (T.split (C.coord g)).2

theorem decompose (g : G) :
    C.negative (C.digits g) * (C.tail g : G) = g := by
  apply C.faithful
  rw [tail, C.product]
  exact T.assemble_split _

theorem digits_mul (x : (i : Fin n) → N i) (k : K) :
    C.digits (C.negative x * (k : G)) = x := by
  obtain ⟨y, rfl⟩ := C.onto k
  rw [digits, C.product, T.split_assemble]

theorem tail_mul (x : (i : Fin n) → N i) (k : K) :
    C.tail (C.negative x * (k : G)) = k := by
  obtain ⟨y, rfl⟩ := C.onto k
  rw [tail, C.product, T.split_assemble]

/-- Multiplication identifies the product of the digit space and
the positive subgroup with the full group. -/
def multiplication : (((i : Fin n) → N i) × K) ≃ G where
  toFun p := C.negative p.1 * (p.2 : G)
  invFun g := (C.digits g, C.tail g)
  left_inv _ := Prod.ext (C.digits_mul _ _) (C.tail_mul _ _)
  right_inv := C.decompose

/-- Right multiplication by an arbitrary positive element changes
only the tail. -/
theorem right_action (g : G) (k : K) :
    C.digits (g * (k : G)) = C.digits g ∧ C.tail (g * (k : G)) = C.tail g * k := by
  have he : g * (k : G) = C.negative (C.digits g) * ((C.tail g * k : K) : G) := by
    rw [Subgroup.coe_mul, ← mul_assoc, C.decompose]
  rw [he, C.digits_mul, C.tail_mul]
  exact ⟨rfl, rfl⟩

theorem repr_coset (g : G) : (C.negative (C.digits g) : G ⧸ K) = (g : G ⧸ K) := by
  have h := QuotientGroup.mk_mul_of_mem (C.negative (C.digits g)) (C.tail g).property
  rw [C.decompose] at h
  exact h.symm

theorem digits_eq_iff (g h : G) :
    C.digits g = C.digits h ↔ (g : G ⧸ K) = (h : G ⧸ K) := by
  constructor
  · intro hx
    rw [← C.repr_coset g, ← C.repr_coset h, hx]
  · intro he
    let k : K := ⟨g⁻¹ * h, QuotientGroup.eq.mp he⟩
    have hk := (C.right_action g k).1
    change C.digits (g * (g⁻¹ * h)) = C.digits g at hk
    rw [mul_inv_cancel_left] at hk
    exact hk.symm

/-- Canonical representatives for the quotient by the right action of K. -/
def cosets : ((i : Fin n) → N i) ≃ (G ⧸ K) where
  toFun x := (C.negative x : G ⧸ K)
  invFun := Quotient.lift C.digits (fun g h hg => (C.digits_eq_iff g h).mpr (Quotient.sound hg))
  left_inv x := by
    change C.digits (C.negative x) = x
    simpa using C.digits_mul x 1
  right_inv z := QuotientGroup.induction_on z C.repr_coset

theorem cosets_symm (g : G) : C.cosets.symm (g : G ⧸ K) = C.digits g := rfl

/-- A change of coefficients preserving the positive subgroup and the
chosen representatives commutes with the digit algorithm. -/
theorem base_change {G' W' : Type*} [Group G'] [AddCommGroup W']
    {N' P' : Fin n → Type*} {K' : Subgroup G'} {T' : Triangular W' N' P'}
    (C' : Chart T' K') (f : G →* G') (hf : ∀ k : K, f (k : G) ∈ K')
    (a : ((i : Fin n) → N i) → ((i : Fin n) → N' i))
    (ha : ∀ x, f (C.negative x) = C'.negative (a x)) (g : G) :
    C'.digits (f g) = a (C.digits g) ∧ (C'.tail (f g) : G') = f (C.tail g : G) := by
  let k : K' := ⟨_, hf (C.tail g)⟩
  have he : f g = C'.negative (a (C.digits g)) * (k : G') := by
    rw [← ha]
    exact (congrArg f (C.decompose g).symm).trans (map_mul f _ _)
  rw [he, C'.digits_mul, C'.tail_mul]
  exact ⟨rfl, rfl⟩

end Chart

/-- Any section of the residue quotient supplies a splitting for one
digit. The section is a function of sets, with no additivity condition. -/
def digitOfSection (P : AddSubgroup W) (s : W ⧸ P → W)
    (hs : ∀ c, (s c : W ⧸ P) = c) : (W ⧸ P) × P ≃ W where
  toFun x := s x.1 + (x.2 : W)
  invFun w := ((w : W ⧸ P), ⟨w - s w, by
    rw [sub_eq_neg_add]
    exact QuotientAddGroup.eq.mp (hs w)⟩)
  left_inv := by
    rintro ⟨c, p⟩
    have hc : ((s c + (p : W) : W) : W ⧸ P) = c :=
      (QuotientAddGroup.mk_add_of_mem _ p.property).trans (hs c)
    refine Prod.ext hc (Subtype.ext ?_)
    change s c + (p : W) - s ((s c + (p : W) : W) : W ⧸ P) = (p : W)
    rw [hc, add_sub_cancel_left]
  right_inv w := add_sub_cancel _ _

end FrobeniusBoundary.Digits

import TriangularFiniteness.Action

/-! Theorem B. Join the transitive local actions to the global permutation
argument. The inputs describe ordinary orbit projections on labelled sets.
All counts, including the fixed counts at the intermediate levels, are
computed from the permutations. -/
namespace TriangularFiniteness
open Finset Local
noncomputable section

/-- A fixed fibre with a fixed letter is realized as a transitive
determinant-one action. Its scalar depth is read at the indicated projection. -/
inductive Realized (q m k : ℕ) : Prop
  | orbit {I X R : Type} [Group I] [Fintype I] [Fintype X] [MulAction I X]
      [MulAction.IsPretransitive I X] [CommRing R] [Nontrivial R] [Fintype R]
      (V : Depth R) (O : Depth.Orbit I X R)
      (size : Fintype.card R = V.q ^ V.e)
      (hd : IsUnit O.T.det)
      (depth : V.scalarDepth O.T = 0 ∨ (V.q ≤ 5 ∧ V.scalarDepth O.T ≤ 2))
      (field : q = V.q) (letters : m = Fintype.card X) (fixed : k = O.letters.card)

theorem Realized.bound {q m k : ℕ} (e : Realized q m k) (p : Prop) : FibreBound m k p := by
  cases e with
  | orbit V O size hd depth _ hm hk =>
    rw [hm,hk]
    exact O.fibre V size hd (fun _ => depth)

def fixes {n : ℕ} (t : Equiv.Perm (Fin n)) (a : ℕ) :=
  univ.filter fun x => (t ^ a) x = x

structure Chain where
  d : ℕ
  N : ℕ → ℕ
  g : ℕ
  m : Fin d → ℕ
  q : Fin d → ℕ
  r : Fin 3 → Fin d → ℕ
  t : ∀ l, Fin 3 → Equiv.Perm (Fin (N l))
  proj : ∀ j : Fin d, Fin (N j) → Fin (N (j.val+1))
  card : ∀ j : Fin d, ∀ y, (univ.filter fun x => proj j x = y).card = m j
  equivariant : ∀ (j : Fin d) i x, proj j (t j i x) = t (j.val+1) i (proj j x)
  localAction : ∀ i a (j : Fin d), ¬ r i j ∣ a →
    ∀ y ∈ fixes (t (j.val+1) i) a,
      let k := ((fixes (t j i) a).filter fun x => proj j x = y).card
      0 < k → Realized (q j) (m j) k
  positive : ∀ l, l ≤ d → 0 < N l
  final_size : N d ≤ 4
  rh : 2 * (g : ℝ) - 2 = (N 0 : ℝ) - ∑ i, cycleCount (t 0 i)
  qpos : ∀ j, 0 < q j
  multiplicity : ∀ s : ℕ, #{j | q j = s} ≤ s ^ 3
  min_size : ∀ j, q j + 1 ≤ 2 * m j
  rpos : ∀ i j, 0 < r i j
  hyperbolic : ∀ j, 2 ^ 53 < m j →
    (∀ i, 2 ≤ r i j) ∧ (∑ i, 1 / (r i j : ℝ)) < 1

namespace Chain
variable (C : Chain)

theorem step (j : Fin C.d) : C.N j = C.N (j.val+1) * C.m j := by
  have h : Set.MapsTo (C.proj j) (univ : Finset _).toSet (univ : Finset _).toSet :=
    fun _ _ => mem_univ _
  simpa only [card_univ, Fintype.card_fin, C.card, sum_const, smul_eq_mul] using
    card_eq_sum_card_fiberwise h

theorem degree : C.N 0 = C.N C.d * ∏ j, C.m j := by
  have h (n : ℕ) (hn : n ≤ C.d) :
      C.N 0 = C.N n * ∏ j : Fin n, C.m (Fin.castLE hn j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (by omega), C.step ⟨n,hn⟩, Fin.prod_univ_castSucc]
      rw [mul_assoc]
      congr 1
      rw [mul_comm]
      rfl
  exact h C.d le_rfl

theorem maps (j : Fin C.d) (i : Fin 3) (a : ℕ) :
    Set.MapsTo (C.proj j) (fixes (C.t j i) a).toSet (fixes (C.t (j.val+1) i) a).toSet := by
  have h (x) : C.proj j ((C.t j i ^ a) x) = (C.t (j.val+1) i ^ a) (C.proj j x) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,C.equivariant,ih]
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (h x).symm.trans (congrArg _ (mem_filter.mp hx).2)⟩


def tower : Tower where
  n := C.N 0
  g := C.g
  d := C.d
  u := C.N C.d
  m := C.m
  q := C.q
  r := C.r
  t := C.t 0
  X := fun i a l => (fixes (C.t l i) a).card
  npos := C.positive _ (Nat.zero_le _)
  mpos := fun j => by have := C.min_size j; omega
  upos := C.positive _ le_rfl
  final_size := C.final_size
  degree := C.degree
  rh := C.rh
  qpos := C.qpos
  multiplicity := C.multiplicity
  min_size := C.min_size
  rpos := C.rpos
  hyperbolic := C.hyperbolic
  start := fun i a => by rw [fixedCount, sum_boole]; rfl
  finish := fun i a => (card_le_univ _).trans_eq (Fintype.card_fin _)
  fibres := by
    intro i a j
    let A := fixes (C.t j i) a
    let B := fixes (C.t (j.val+1) i) a
    let f := fun y => (A.filter fun x => C.proj j x = y).card
    let e : Fin B.card ≃ ↥B :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    refine ⟨fun y => f (e y), ?_, ?_⟩
    · exact (card_eq_sum_card_fiberwise (C.maps j i a)).trans
        ((sum_finset_coe f B).symm.trans (Equiv.sum_comp e (fun y : B => f y)).symm)
    · intro y
      have hk : f (e y) ≤ C.m j := by
        rw [← C.card j (e y)]
        exact card_le_card (fun x hx =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      refine ⟨hk, fun hmiss hpos => ?_⟩
      have orbit := C.localAction i a j hmiss _ (e y).property hpos
      exact (orbit.bound True).2 trivial hpos

theorem degree_bound :
    (C.N 0 : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((C.g : ℝ) - 1)) :=
  C.tower.degree_bound

theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : Chain,
      (A.N 0 : ℝ) / 42 - B * (A.N 0 : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (A.g : ℝ) - 2 := by
  obtain ⟨B,hB,h⟩ := Tower.genus_bound ε he
  exact ⟨B,hB,fun A => h A.tower⟩

theorem finite_markings (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ A : Chain, A.g ≤ g ∧ (⟨A.N 0,A.t 0⟩ : Tower.Labelled) = p} := by
  apply (Tower.finite_markings g).subset
  rintro p ⟨A,h,hp⟩
  exact ⟨A.tower,h,hp⟩

end Chain
end
end TriangularFiniteness

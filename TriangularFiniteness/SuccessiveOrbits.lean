import TriangularFiniteness.OrbitRealization
import TriangularFiniteness.Recurring

/-! Quotient the actual action one coordinate at a time. Trivial steps
    disappear, including those made trivial by previous quotients. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset

variable {G J : Type} [Group G]

structure Run (C : J → Coordinate G) where
  d : ℕ
  A : ℕ → Action G
  label : Fin d → J
  inj : Function.Injective label
  step : ∀ j : Fin d, (A j).Step (C (label j)).factor (A (j.val+1))
  active : ∀ j : Fin d, Coordinate.active (A j) (C (label j))

namespace Run

variable {C : J → Coordinate G}

def empty (C : J → Coordinate G) (X : Action G) : Run C where
  d := 0
  A _ := X
  label := Fin.elim0
  inj i := Fin.elim0 i
  step i := Fin.elim0 i
  active i := Fin.elim0 i

variable (L : Run C)

/-- Kernels can only grow when passing to orbit sets. -/
theorem preserves (g : G) (h : (L.A 0).act g = 1) : (L.A L.d).act g = 1 := by
  have aux (n) (hn : n ≤ L.d) : (L.A n).act g = 1 := by
    induction n with
    | zero => exact h
    | succ n ih => exact (L.step ⟨n,hn⟩).preserves _ (ih (by omega))
  exact aux L.d le_rfl

def put (X : Action G) (k : J) (P : X.Step (C k).factor (L.A 0))
    (ha : Coordinate.active X (C k)) (hf : ∀ j, k ≠ L.label j) : Run C where
  d := L.d + 1
  A := fun i => Nat.casesOn i X L.A
  label := Fin.cons k L.label
  inj := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => (hf _ h).elim
    · exact fun h => (hf _ h.symm).elim
    · exact fun h => congrArg Fin.succ (L.inj h)
  step := by
    intro j
    cases j using Fin.cases with
    | zero => exact P
    | succ i => exact L.step i
  active := by
    intro j
    cases j using Fin.cases with
    | zero => exact ha
    | succ i => exact L.active i

/-- Only the coordinates supplied in s may be used, each at most once.
    In the final permutation representation all of them act trivially. -/
theorem build (C : J → Coordinate G) (s : Finset J) (X : Action G) :
    ∃ L : Run C, L.A 0 = X ∧ (∀ j, L.label j ∈ s) ∧
      ∀ k ∈ s, ∀ i, (L.A L.d).act ((C k).inc i) = 1 := by
  induction s using Finset.induction_on generalizing X with
  | empty => exact ⟨empty C X,rfl,fun i => Fin.elim0 i,by simp⟩
  | @insert k s hk ih =>
    by_cases ha : Coordinate.active X (C k)
    · obtain ⟨Y,⟨P⟩⟩ := X.exists_step (C k).factor
      obtain ⟨T,rfl,ht,hkill⟩ := ih Y
      have hf : ∀ j, k ≠ T.label j := fun j h => hk (h.symm ▸ ht j)
      refine ⟨T.put X k P ha hf,rfl,?_,?_⟩
      · intro j
        change Fin (T.d+1) at j
        cases j using Fin.cases with
        | zero => exact mem_insert_self _ _
        | succ i => exact mem_insert_of_mem (ht i)
      · intro l hl i
        rcases mem_insert.mp hl with rfl | hl
        · exact T.preserves _ (P.kills i)
        exact hkill _ hl i
    · obtain ⟨T,rfl,ht,hkill⟩ := ih X
      refine ⟨T,rfl,fun j => mem_insert_of_mem (ht j),?_⟩
      intro l hl i
      rcases mem_insert.mp hl with rfl | hl
      · exact T.preserves _ (by_contra fun e => ha ⟨i,e⟩)
      exact hkill _ hl i

end Run
end
end TriangularFiniteness.ProductAction

namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset Recurring

variable {G J : Type} [Group G]

/-- A common model for the projective residue group at the coordinates
    with residue size q. The supported special images have trivial
    projective centralizer and are nontrivial. -/
structure Residue (C : J → Coordinate G) (q : ℕ) where
  P : Type
  [group : Group P]
  [finite : Fintype P]
  size : Fintype.card P ≤ q ^ 3
  p : ∀ j, (C j).V.q = q → G →* P
  support : ∀ j h k, j ≠ k → ∀ s, p j h ((C k).inc s) = 1
  moves : ∀ j h, ∃ s, p j h ((C j).inc s) ≠ 1
  cent : ∀ j h g, (∀ s, g * p j h ((C j).inc s) * g⁻¹ = p j h ((C j).inc s)) → g = 1

attribute [instance] Residue.group Residue.finite

/-- Assumptions only about the marked group and its coordinates, before
    an action or a stabilizer is chosen. The square clause expresses the
    exponent-two property of determinant square classes. -/
structure Family (C : J → Coordinate G) (t : Fin 3 → G) where
  product : t 0 * t 1 * t 2 = 1
  gen : Subgroup.closure ({t 0,t 1} : Set G) = ⊤
  square : ∀ g : G, g*g ∈ Subgroup.closure (⋃ k, Set.range (C k).inc)
  residue : ∀ q : ℕ, 0 < q → Residue C q
  orders : ∀ k, (C k).Orders t

namespace Family
variable {C : J → Coordinate G} {t : Fin 3 → G} (D : Family C t)

include D in
theorem multiplicity (L : Run C) (q : ℕ) :
    #{j | (C (L.label j)).V.q = q} ≤ q ^ 3 := by
  let s : Finset (Fin L.d) := {j | (C (L.label j)).V.q = q}
  by_cases hs : s.Nonempty
  · have hq (j : s) : (C (L.label j)).V.q = q := (mem_filter.mp j.property).2
    obtain ⟨j,hj⟩ := hs
    have hpos : 0 < q := by
      rw [← hq ⟨j,hj⟩]
      exact lt_of_lt_of_le (by decide : 0 < 2) (C _).V.hq
    let B := D.residue q hpos
    let p : s → G →* B.P := fun i => B.p (L.label i) (hq i)
    have hsep (i j : s) (h : i ≠ j) : ∃ w, p i w = 1 ∧ p j w ≠ 1 := by
      obtain ⟨a,ha⟩ := B.moves _ (hq j)
      have hd : L.label i ≠ L.label j := fun e => h (Subtype.ext (L.inj e))
      exact ⟨_,B.support _ (hq i) _ hd a,ha⟩
    have hc (i : s) g (h : ∀ w, g * p i w * g⁻¹ = p i w) : g = 1 :=
      B.cent _ (hq i) g (fun a => h ((C (L.label i)).inc a))
    exact (Fintype.card_coe s).symm.le.trans
      ((pair_count_of_projections _ _ D.gen p hsep hc).trans B.size)
  change s.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
  exact Nat.zero_le _

include D in
theorem final_size (A : Action G) (hkill : ∀ k s, A.act ((C k).inc s) = 1) : A.n ≤ 4 := by
  have hk : Subgroup.closure (⋃ k, Set.range (C k).inc) ≤ A.act.ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨k,s,rfl⟩ := Set.mem_iUnion.mp hg
    exact hkill k s
  have hsq (g) : A.act g * A.act g = 1 := by
    rw [← map_mul]
    exact hk (D.square g)
  have hprod : A.act (t 0) * A.act (t 1) * A.act (t 2) = 1 := by
    rw [← map_mul, ← map_mul, D.product, map_one]
  let S := Subgroup.closure ({A.act (t 0), A.act (t 1)} : Set (Equiv.Perm (Fin A.n)))
  have ht (x y : Fin A.n) : ∃ g ∈ S, g x = y := by
    obtain ⟨g,hg⟩ := A.trans x y
    have hm : Subgroup.closure ({t 0,t 1} : Set G) ≤ S.comap A.act := by
      apply (Subgroup.closure_le _).mpr
      intro u hu
      apply Subgroup.subset_closure
      rcases (show u = t 0 ∨ u = t 1 from hu) with rfl | rfl <;> simp
    rw [D.gen] at hm
    exact ⟨_,hm (Subgroup.mem_top g),hg⟩
  let T := Triple.ofPerm _ _ _ (hsq _) (hsq _) (hsq _) hprod ht
  haveI : Nonempty (Fin A.n) := ⟨⟨0,A.pos⟩⟩
  have h := T.degrees
  rw [Fintype.card_fin] at h
  omega

def chain (L : Run C) (hkill : ∀ k s, (L.A L.d).act ((C k).inc s) = 1)
    (g : ℕ) (rh : 2 * (g : ℝ) - 2 =
      ((L.A 0).n : ℝ) - ∑ i, cycleCount ((L.A 0).act (t i))) : Chain where
  d := L.d
  N l := (L.A l).n
  g := g
  m j := (L.step j).m
  q j := (C (L.label j)).V.q
  r i j := (D.orders (L.label j)).r i
  t l i := (L.A l).act (t i)
  proj j := (L.step j).π
  card j := (L.step j).card
  equivariant j i := (L.step j).equivariant (t i)
  localAction i a j := Coordinate.realized (L.step j) (D.orders _) i a
  positive l _ := (L.A l).pos
  final_size := D.final_size _ hkill
  rh := rh
  qpos j := lt_of_lt_of_le (by decide : 0 < 2) (C _).V.hq
  multiplicity := D.multiplicity L
  min_size j := Coordinate.min_size (L.step j) (L.active j)
  rpos i j := lt_of_lt_of_le (by decide : 0 < 2) ((D.orders _).lower i)
  hyperbolic j _ := ⟨(D.orders _).lower,(D.orders _).hyp⟩

end Family
end
end TriangularFiniteness.ProductAction

namespace TriangularFiniteness.ProductAction
noncomputable section
open Finset
open scoped Classical

variable {G J : Type} [Group G] [Fintype J] {C : J → Coordinate G} {t : Fin 3 → G}

def marked (A : Action G) (t : Fin 3 → G) : Tower.Labelled :=
  ⟨A.n,fun i => A.act (t i)⟩

def Hurwitz (A : Action G) (t : Fin 3 → G) (g : ℕ) : Prop :=
  2 * (g : ℝ) - 2 = (A.n : ℝ) - ∑ i, cycleCount (A.act (t i))

namespace Family

variable (D : Family C t)

include D in
/-- Construct the entire Chain from one transitive permutation action.
    No quotient, fibre counts, orbit sizes or fixed-point bounds are inputs. -/
theorem exists_chain (A : Action G) (g : ℕ) (rh : Hurwitz A t g) :
    ∃ B : Chain, B.g = g ∧ (⟨B.N 0,B.t 0⟩ : Tower.Labelled) = marked A t := by
  obtain ⟨L,rfl,_,h⟩ := Run.build C univ A
  exact ⟨D.chain L (fun k => h k (mem_univ k)) g rh,rfl,rfl⟩

include D in
theorem degree_bound (A : Action G) (g : ℕ) (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) := by
  obtain ⟨B,rfl,hB⟩ := D.exists_chain A g rh
  have he : B.N 0 = A.n := congrArg Sigma.fst hB
  rw [← he]
  exact B.degree_bound

/-- Uniform in the group, the number of factors, the rings and the action. -/
theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Coordinate H}
      {x : Fin 3 → H}, Family F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - K * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 := by
  obtain ⟨K,hK,bound⟩ := Chain.genus_bound ε he
  refine ⟨K,hK,?_⟩
  intro H I _ _ F x d A g rh
  obtain ⟨B,rfl,hB⟩ := d.exists_chain A g rh
  have hn : B.N 0 = A.n := congrArg Sigma.fst hB
  rw [← hn]
  exact bound B

theorem finite_markings (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Coordinate H) (x : Fin 3 → H) (_ : Family F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} := by
  apply (Chain.finite_markings g).subset
  rintro p ⟨H,I,hg,hi,F,x,d,A,h,hle,rh,rfl⟩
  obtain ⟨B,rfl,hB⟩ := d.exists_chain A h rh
  exact ⟨B,hle,hB⟩

end Family
end
end TriangularFiniteness.ProductAction

import FourteenCovers.PolarCover

/-! Any connected (2,3,5) action on sixty letters has the same
pointed flag table. A nonidentity deck turn singles out the two
opposite cycles that it preserves. -/
namespace FourteenCovers.Cyclic
open Voltage
open scoped Classical
noncomputable section

variable {X : Type}

structure Icosahedron (X : Type) where
  R : Equiv.Perm X
  S : Equiv.Perm X
  T : Equiv.Perm X
  half : R^2 = 1
  third : S^3 = 1
  fifth : T^5 = 1
  prod : R*S*T = 1
  connected : ∀ U : Set X, U.Nonempty → (∀ x ∈ U, R x ∈ U) →
    (∀ x ∈ U, T x ∈ U) → ∀ x, x ∈ U

namespace Icosahedron

variable (A : Icosahedron X)

abbrev Pair (X : Type) := Equiv.Perm Flag × Equiv.Perm X
def r' : Pair X := (a,A.R)
def s' : Pair X := (b,A.S)
def t' : Pair X := (c,A.T)
def group := Subgroup.closure ({A.r',A.s'} : Set (Pair X))

theorem memR : A.r' ∈ A.group := Subgroup.subset_closure (by simp)
theorem memS : A.s' ∈ A.group := Subgroup.subset_closure (by simp)
theorem prod' : A.r' * A.s' * A.t' = 1 := Prod.ext
  (Equiv.ext fun i => (relation i).1) A.prod

theorem memT : A.t' ∈ A.group := by
  rw [eq_inv_of_mul_eq_one_right A.prod']
  exact A.group.inv_mem (A.group.mul_mem A.memR A.memS)

theorem generated : Subgroup.closure
    ({(⟨A.r',A.memR⟩ : A.group),⟨A.s',A.memS⟩} : Set A.group) = ⊤ := by
  apply top_unique
  intro g _
  let H := Subgroup.closure ({(⟨A.r',A.memR⟩ : A.group),⟨A.s',A.memS⟩} : Set A.group)
  have he : A.group ≤ H.map A.group.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases (show x = A.r' ∨ x = A.s' from hx) with rfl|rfl
    · exact ⟨_,Subgroup.subset_closure (Set.mem_insert _ _),rfl⟩
    exact ⟨_,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)),rfl⟩
  obtain ⟨y,hy,ey⟩ := he g.2
  exact (show y = g from Subtype.ext ey) ▸ hy

def flagAt (g : A.group) : Flag := g.val.1 0
def atPoint (x : X) (g : A.group) : X := g.val.2 x

theorem onto : Function.Surjective A.flagAt := by
  have aux (n k : ℕ) : ∃ g : A.group, A.flagAt g = walk n k := by
    induction n generalizing k with
    | zero => exact ⟨1,rfl⟩
    | succ n ih =>
      rw [walk]
      split
      · exact ⟨1,rfl⟩
      obtain ⟨g,e⟩ := ih (k/2)
      split
      · exact ⟨(⟨A.r',A.memR⟩ : A.group) * g,congrArg a e⟩
      exact ⟨(⟨A.t',A.memT⟩ : A.group) * g,congrArg c e⟩
  intro i
  obtain ⟨g,hg⟩ := aux 10 (path i)
  exact ⟨g,hg.trans (spanning i)⟩

theorem transitive (x : X) : Function.Surjective (A.atPoint x) := by
  apply A.connected (Set.range (A.atPoint x)) ⟨x,1,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨(⟨A.r',A.memR⟩ : A.group)*g,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨(⟨A.t',A.memT⟩ : A.group)*g,rfl⟩

variable [Fintype X]

private theorem regular_bound {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (u v : H) (hgen : Subgroup.closure ({u,v} : Set H) = ⊤)
    (hu : (u : G)^2 = 1) (hv : (v : G)^3 = 1) (ht : ((u : G)*v)^5 = 1) :
    Nat.card H ≤ 60 := by
  apply TriangularFiniteness.ProductAction.spherical _ _ hgen
  refine ⟨?_,?_,.inr (.inr ?_)⟩ <;> apply Subtype.ext <;>
    simp only [Subgroup.coe_pow,Subgroup.coe_mul,Subgroup.coe_one,hu,hv,ht]

theorem size : Fintype.card A.group = 60 := by
  have hr : A.r'^2 = 1 := Prod.ext (Equiv.ext fun i => congrArg Prod.fst (returns i).1) A.half
  have hs : A.s'^3 = 1 := Prod.ext (Equiv.ext fun i => congrArg Prod.fst (returns i).2.1) A.third
  have ht : A.t'^5 = 1 := Prod.ext (Equiv.ext fun i => congrArg Prod.fst (returns i).2.2.1) A.fifth
  have hab : (A.r'*A.s')^5 = 1 := by rw [eq_inv_of_mul_eq_one_left A.prod',inv_pow,ht,inv_one]
  have hm := regular_bound A.group _ _ A.generated hr hs hab
  exact le_antisymm (by simpa only [Nat.card_eq_fintype_card] using hm)
    (by simpa only [Voltage.Flag,Fintype.card_fin] using Fintype.card_le_of_surjective _ A.onto)

theorem label (card : Fintype.card X = 60) (x : X) :
    ∃ e : Flag ≃ X, e 0 = x ∧ (∀ i, e (a i) = A.R (e i)) ∧
      (∀ i, e (b i) = A.S (e i)) ∧ (∀ i, e (c i) = A.T (e i)) := by
  let f := Equiv.ofBijective A.flagAt ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨A.onto,by rw [A.size,Fintype.card_fin]⟩)
  let g := Equiv.ofBijective (A.atPoint x) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨A.transitive x,A.size.trans card.symm⟩)
  let e := f.symm.trans g
  have eq (z : A.group) : e (A.flagAt z) = A.atPoint x z := congrArg g (f.symm_apply_apply z)
  refine ⟨e,eq 1,?_,?_,?_⟩
  · intro i
    obtain ⟨z,rfl⟩ := A.onto i
    rw [eq]
    exact eq ((⟨A.r',A.memR⟩ : A.group)*z)
  · intro i
    obtain ⟨z,rfl⟩ := A.onto i
    rw [eq]
    exact eq ((⟨A.s',A.memS⟩ : A.group)*z)
  · intro i
    obtain ⟨z,rfl⟩ := A.onto i
    rw [eq]
    exact eq ((⟨A.t',A.memT⟩ : A.group)*z)

end Icosahedron

def across (j : Flag) : ℕ → ℕ → Flag
  | 0, _ => j
  | n+1, k => if k ≤ 1 then j else
      (if k % 2 = 0 then r.go else t.go) (across j n (k / 2))

def along : ℕ → Flag → Flag
  | 0,i => i
  | k+1,i => t.go (along k i)

theorem along_pow (k : ℕ) (i : Flag) : along k i = (c^k) i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [along,ih,pow_succ']; rfl

theorem along_zero (k : Fin 5) : (c^k.val) 0 = (⟨k.val,by omega⟩ : Flag) := by
  rw [← along_pow]
  revert k
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem turn_check : ∀ j : Fin 5, j ≠ 0 → ∀ i : Flag, ¬ north i → ¬ south i →
    ∀ k : Fin 5, across ⟨j.val,by omega⟩ 10 (path i) ≠ along k.val i := by
  decide +kernel

theorem only_poles (d : Flag → Flag) (ha : ∀ i, d (a i) = a (d i))
    (hc : ∀ i, d (c i) = c (d i)) (ne : d 0 ≠ 0)
    (fixed : ∃ k : Fin 5, d 0 = (c^k.val) 0)
    (i : Flag) (hn : ¬ north i) (hs : ¬ south i) (k : Fin 5) : d i ≠ (c^k.val) i := by
  obtain ⟨j,hj⟩ := fixed
  rw [along_zero] at hj
  have he (n l : ℕ) : d (walk n l) = across (d 0) n l := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      rw [walk,across]
      split
      · rfl
      rw [← ih]
      split
      · exact ha _
      · exact hc _
  have E := he 10 (path i)
  rw [spanning,hj] at E
  rw [E,← along_pow]
  exact turn_check j (by rintro rfl; exact ne hj) i hn hs k

end
end FourteenCovers.Cyclic

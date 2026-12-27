import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bases
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-!
# The first visit to the last sector

The proof needs finitely many disjoint open sets covering the complement of a
connected wall. It makes no connectedness assumption on the sets themselves.
-/

open Set TopologicalSpace

namespace MoorePods

/-- Each point off the wall answers the question in exactly one of m ways. -/
structure Question (m : ℕ) (X : Type*) [TopologicalSpace X] where
  wall : Set X
  connected : IsConnected wall
  sector : Fin m → Set X
  isOpen : ∀ j, IsOpen (sector j)
  nonempty : ∀ j, (sector j).Nonempty
  covers : ∀ x, x ∉ wall ↔ ∃ j, x ∈ sector j
  unique : ∀ {i j x}, x ∈ sector i → x ∈ sector j → i = j

namespace Question

variable {m : ℕ} {X : Type*} [TopologicalSpace X] (Q R : Question m X)

private def other (a : Fin m) : Set X := {x | x ∉ Q.wall ∧ x ∉ Q.sector a}

private theorem other_open (a : Fin m) : IsOpen (Q.other a) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨b, hb⟩ := (Q.covers x).mp hx.1
  refine ⟨Q.sector b, ?_, Q.isOpen b, hb⟩
  intro y hy
  exact ⟨(Q.covers y).mpr ⟨b, hy⟩, fun h => hx.2 (Q.unique hy h ▸ hb)⟩

private theorem facing (h : Disjoint Q.wall R.wall) :
    ∃ a, R.wall ⊆ Q.sector a := by
  obtain ⟨x, xr⟩ := R.connected.nonempty
  obtain ⟨a, xa⟩ := (Q.covers x).mp (disjoint_left.mp h.symm xr)
  refine ⟨a, R.connected.isPreconnected.subset_left_of_subset_union
    (Q.isOpen a) (Q.other_open a) ?_ ?_ ⟨x, xr, xa⟩⟩
  · exact disjoint_left.mpr fun _ hy ho => ho.2 hy
  · intro y yr
    by_cases ya : y ∈ Q.sector a
    · exact Or.inl ya
    · exact Or.inr ⟨disjoint_left.mp h.symm yr, ya⟩

/-- A negative answer to one question determines the answer to the other.
The union covers even points on either wall. -/
theorem facing_cover [ConnectedSpace X] (h : Disjoint Q.wall R.wall) :
    ∃ a b, ∀ x, x ∈ Q.sector a ∨ x ∈ R.sector b := by
  obtain ⟨a, ra⟩ := Q.facing R h
  obtain ⟨b, qb⟩ := R.facing Q h.symm
  obtain ⟨x, xr⟩ := R.connected.nonempty
  suffices univ ⊆ Q.sector a ∪ R.sector b from ⟨a, b, fun y => this (mem_univ y)⟩
  apply isPreconnected_univ.subset_left_of_subset_union
    ((Q.isOpen a).union (R.isOpen b)) ((Q.other_open a).inter (R.other_open b))
  · exact disjoint_left.mpr fun _ hy ho => hy.elim ho.1.2 ho.2.2
  · intro y _
    by_cases hy : y ∈ Q.sector a ∪ R.sector b
    · exact Or.inl hy
    · have na : y ∉ Q.sector a := fun ya => hy (Or.inl ya)
      have nb : y ∉ R.sector b := fun yb => hy (Or.inr yb)
      exact Or.inr ⟨⟨fun yq => nb (qb yq), na⟩, fun yr => na (ra yr), nb⟩
  · exact ⟨x, mem_univ x, Or.inl (ra xr)⟩

variable {p : ℕ → X}

/-- The first n points, numbered from zero, meet all m sectors. -/
def Complete (p : ℕ → X) (n : ℕ) : Prop :=
  ∀ j, ∃ i < n, p i ∈ Q.sector j

theorem eventually_complete (hp : DenseRange p) : ∃ n, Q.Complete p n := by
  choose i hi using fun j => hp.exists_mem_open (Q.isOpen j) (Q.nonempty j)
  exact ⟨Finset.univ.sup i + 1, fun j =>
    ⟨i j, Nat.lt_succ_of_le (Finset.le_sup (f := i) (Finset.mem_univ j)), hi j⟩⟩

open Classical in
/-- The length of the shortest complete prefix. -/
noncomputable def last (hp : DenseRange p) : ℕ := Nat.find (Q.eventually_complete hp)

theorem last_spec (hp : DenseRange p) :
    Q.Complete p (Q.last hp) ∧ ∀ n < Q.last hp, ¬ Q.Complete p n := by
  classical
  exact ⟨Nat.find_spec (Q.eventually_complete hp), fun _ => Nat.find_min (Q.eventually_complete hp)⟩

/-- The last point is the first in its own sector. -/
theorem first_in_sector {n : ℕ} (hc : Q.Complete p (n+1)) (hn : ¬ Q.Complete p n)
    {a} (ha : p n ∈ Q.sector a) : ∀ i < n, p i ∉ Q.sector a := by
  intro i hi h
  apply hn
  intro j
  obtain ⟨k, hk, hj⟩ := hc j
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
  · exact ⟨i, hi, Q.unique ha hj ▸ h⟩
  · exact ⟨k, lt, hj⟩

private theorem one_point_left (hm : 3 ≤ m) {n : ℕ} {a b} (cover : ∀ x, x ∈ Q.sector a ∨ x ∈ R.sector b)
    (hc : Q.Complete p (n+1)) (hn : ¬ Q.Complete p n)
    (ha : p n ∈ Q.sector a) : ¬ R.Complete p (n+1) := by
  intro hr
  have both (j) (hj : j ≠ b) : p n ∈ R.sector j := by
    obtain ⟨i, hi, h⟩ := hr j
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · exact h
    · exact (hj (R.unique h ((cover _).resolve_left (Q.first_in_sector hc hn ha i lt)))).elim
  have two : 1 < (Finset.univ.erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, k, hj, hk, ne⟩ := Finset.one_lt_card_iff.mp two
  exact ne (R.unique (both j (Finset.mem_erase.mp hj).1) (both k (Finset.mem_erase.mp hk).1))

/-- Disjoint walls have different stopping times for the very same sequence. -/
theorem last_ne [ConnectedSpace X] (hm : 3 ≤ m) (hp : DenseRange p) (h : Disjoint Q.wall R.wall) :
    Q.last hp ≠ R.last hp := by
  intro eq
  have hQ := Q.last_spec hp
  have hR := R.last_spec hp
  rw [← eq] at hR
  obtain ⟨a, b, cover⟩ := Q.facing_cover R h
  cases e : Q.last hp with
  | zero =>
    rw [e] at hQ
    obtain ⟨_, hi, _⟩ := hQ.1 a
    exact Nat.not_lt_zero _ hi
  | succ n =>
    rw [e] at hQ hR
    rcases cover (p n) with ha | hb
    · exact Q.one_point_left R hm cover hQ.1 (hQ.2 n n.lt_succ_self) ha hR.1
    · exact R.one_point_left Q hm (fun x => (cover x).symm) hR.1 (hR.2 n n.lt_succ_self) hb hQ.1

theorem countable [ConnectedSpace X] [SeparableSpace X] {ι : Type*} (hm : 3 ≤ m)
    (F : ι → Question m X)
    (h : Pairwise fun i j => Disjoint (F i).wall (F j).wall) : Countable ι := by
  obtain ⟨p, hp⟩ := exists_dense_seq X
  have inj : Function.Injective (fun i => (F i).last hp) :=
    fun i j eq => Classical.byContradiction fun ne => (F i).last_ne (F j) hm hp (h ne) eq
  exact inj.countable

end Question
end MoorePods

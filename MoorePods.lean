import MoorePods.Disks
import MoorePods.Segments

/-!
# Moore's theorem for planar pods

First count disjoint pods spanning a single disk by the index of the
last sector visited. Then cut arbitrary pods down to countably many disks.
-/

open Set TopologicalSpace

namespace MoorePods

variable {ι : Type*} {m : ℕ}

/-- The fixed-disk form of the theorem. -/
theorem countable_spanning (hm : 3 ≤ m) (T : ι → Pod m) {z : ℂ} {r : ℝ}
    (hs : ∀ i, (T i).Spans z r)
    (hd : Pairwise fun i j => Disjoint (T i).carrier (T j).carrier) : Countable ι := by
  rcases isEmpty_or_nonempty ι with h | h
  · infer_instance
  obtain ⟨i⟩ := h
  let o : Fin m := ⟨0, by omega⟩
  have ne := ((T i).connected o).nonempty.mono ((T i).subset_closedBall (hs i))
  letI : Nonempty (Disk z r) := ne.to_subtype
  choose Q hQ using fun j => (T j).question o (hs j)
  obtain ⟨p, hp⟩ := exists_dense_seq (Disk z r)
  have separate (j k : ι) (hjk : j ≠ k) : Disjoint (Q j).wall (Q k).wall := by
    rw [hQ j, hQ k]
    exact disjoint_left.mpr fun _ hj hk => disjoint_left.mp (hd hjk) hj hk
  have inj : Function.Injective (fun j => (Q j).last hp) :=
    fun j k eq => Classical.byContradiction fun ne =>
      (Q j).last_ne_by_segments (Q k) hm hp (separate j k ne) eq
  exact inj.countable

/-- Pairwise disjoint m-pods in the plane are countable for every m ≥ 3. -/
theorem countable_pods (hm : 3 ≤ m) (T : ι → Pod m)
    (hd : Pairwise fun i j => Disjoint (T i).carrier (T j).carrier) : Countable ι := by
  let S (c : DiskCode) := {i | (T i).Straddles c.center c.radius}
  have small (c : DiskCode) : (S c).Countable := by
    choose U sub spans using fun i : S c => (T i).trim (z := c.center) (r := c.radius) i.property
    apply countable_coe_iff.mp
    apply countable_spanning hm U spans
    intro i j hij
    exact (hd (fun h => hij (Subtype.ext h))).mono (sub i) (sub j)
  apply countable_univ_iff.mp
  apply (countable_iUnion small).mono
  intro i _
  exact mem_iUnion.mpr ((T i).rational_disk ⟨0, by omega⟩)

/-- Moore's theorem for simple triods. -/
theorem moore (T : ι → Pod 3)
    (hd : Pairwise fun i j => Disjoint (T i).carrier (T j).carrier) : Countable ι :=
  countable_pods le_rfl T hd

end MoorePods

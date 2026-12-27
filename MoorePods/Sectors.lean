import MoorePods.Boundary
import MoorePods.Question
import MoorePods.Side

/-!
# An open partition for a spanning pod

Compare one arm with each of the others. The resulting sign vectors
distinguish m probes on the boundary. Give each of these vectors its
own label and assign any unused patterns to one of the same labels.
-/

open Set

namespace MoorePods

/-- Turn m distinguishable probes into a question with exactly m answers. -/
private theorem question_of_probes {m : ℕ} [Nonempty (Fin m)]
    {X Y : Type} [TopologicalSpace X] {W : Set X}
    (hw : IsConnected W) (ho : IsOpen Wᶜ)
    {f : ↥(Wᶜ) → Y} (hf : IsLocallyConstant f) {p : Fin m → ↥(Wᶜ)}
    (hp : Function.Injective (f ∘ p)) : ∃ Q : Question m X, Q.wall = W := by
  let label := Function.invFun (f ∘ p) ∘ f
  have visit (i) : label (p i) = i := Function.leftInverse_invFun hp i
  have hl : IsLocallyConstant label := hf.comp _
  refine ⟨{
    wall := W
    connected := hw
    sector := fun j => Subtype.val '' {x | label x = j}
    isOpen := fun j => ho.isOpenMap_subtype_val _ (hl.isOpen_fiber j)
    nonempty := fun j => ⟨_, p j, visit j, rfl⟩
    covers := ?_
    unique := ?_ }, rfl⟩
  · intro x
    constructor
    · exact fun hx => ⟨_, ⟨x, hx⟩, rfl, rfl⟩
    · rintro ⟨_, y, _, rfl⟩
      exact y.property
  · rintro i j _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have eq : y = x := Subtype.ext e
    subst y
    exact (show label x = i from hx).symm.trans hy

abbrev Disk (z : ℂ) (r : ℝ) := ↥(Metric.closedBall z r)

namespace Pod

variable {m : ℕ} (T : Pod m) {z : ℂ} {r : ℝ}

private theorem off_of_boundary (hs : T.Spans z r) {x : ℂ} (hx : dist x z = r)
    (h : ∀ i, x ≠ T.arm i 1) : x ∉ T.carrier := by
  intro mem
  obtain ⟨i, t, ht, e⟩ := mem_iUnion.mp mem
  rcases ht.2.eq_or_lt with rfl | lt
  · exact h i e.symm
  · exact ((hs i).2 t ⟨ht.1, lt⟩).ne (e ▸ hx)

/-- Every spanning m-pod gives an m-way open partition of its complement.
No plane separation theorem is assumed. -/
theorem question (o : Fin m) (hs : T.Spans z r) :
    ∃ Q : Question m (Disk z r), Q.wall = {x | x.val ∈ T.carrier} := by
  letI : Nonempty (Fin m) := ⟨o⟩
  let W : Set (Disk z r) := {x | x.val ∈ T.carrier}
  have hw : IsConnected W := by
    letI := isConnected_iff_connectedSpace.mp (T.connected o)
    rw [show W = range (inclusion (T.subset_closedBall hs)) from
      (range_inclusion (T.subset_closedBall hs)).symm]
    exact isConnected_range (continuous_inclusion _)
  have ho : IsOpen Wᶜ := (T.compact.isClosed.preimage continuous_subtype_val).isOpen_compl
  let q (x : ↥(Wᶜ)) := x.val.val
  have test {i j : Fin m} (h : i ≠ j) := T.side hs q
    (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.val.property)
    (fun x => x.property) h
  let J := {j : Fin m // o ≠ j}
  choose b hb bval using fun j : J => test j.property
  have haz : T.arm o 1 ≠ z := by
    intro e
    have pos := dist_nonneg.trans_lt ((hs o).2 0 ⟨le_rfl, zero_lt_one⟩)
    exact pos.ne ((dist_eq_zero.mpr e).symm.trans (hs o).1)
  have inj : Function.Injective (fun i => T.arm i 1) :=
    fun _ _ e => Classical.byContradiction fun h => T.tips_ne h e
  obtain ⟨w, hwit, hinj⟩ := boundary_witnesses _ (fun j => (hs j).1) inj o haz
  let p (i) : ↥(Wᶜ) := ⟨⟨w i, (hwit i).1.le⟩, T.off_of_boundary hs (hwit i).1 (hwit i).2⟩
  let signs := LocallyConstant.unflip (fun j : J => ⟨b j, hb j⟩)
  apply question_of_probes hw ho signs.isLocallyConstant (p := p)
  intro i k e
  apply hinj
  funext j
  have same : b j (p i) = b j (p k) := congrFun e j
  rw [bval j (p i) (hwit i).1, bval j (p k) (hwit k).1] at same
  exact same

end Pod
end MoorePods

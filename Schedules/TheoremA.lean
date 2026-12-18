import Schedules.Glue
import Schedules.VolumeCutoff
import Schedules.PaperWeights

/-! The continuous Schedule Theorem and the stronger, unreduced fitting lifts.
On each closed set (1) use the first grid contributing a side of the box. -/
noncomputable section
namespace Schedules
open Set
variable {n : ℕ} {A X : Type} [TopologicalSpace X]

/-- The definition in §2 only requires the positive locus to lie in the set. -/
def Numerable (U : A → Set X) : Prop :=
  ∃ u : PartitionOfUnity A X univ, ∀ a x, 0 < u a x → x ∈ U a

theorem Numerable.of_subordinate {U : A → Set X}
    (h : ∃ u : PartitionOfUnity A X univ, u.IsSubordinate U) : Numerable U := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun a _ hx => hu a (subset_tsupport _ (Function.mem_support.mpr hx.ne'))⟩

def HasChoice (n : ℕ) (U : A → Set X) : Prop :=
  ∃ h : C(Cube n, X) → Schedule n A, Continuous h ∧ ∀ f : C(Cube n, X), Fits U f (h f)

/-- A fixed label array over each closed piece. Equality of ranges says that
the same list of geometric intervals is used on each coordinate axis. -/
def EqualAxisLifts (U : A → Set X) (h : C(Cube n, X) → Schedule n A) : Prop :=
  ∃ (ι : Type) (F : ι → Set C(Cube n, X)), LocallyFinite F ∧ (∀ b, IsClosed (F b)) ∧
    (∀ y, ∃ b, y ∈ F b) ∧ ∀ b, ∃ (S : Shape n A) (R : F b → Chart S),
      Continuous R ∧ ∀ y, q ⟨S, R y⟩ = h y.val ∧ RawFits U y.val ⟨S, R y⟩ ∧
        ∀ i j, range ((R y).val i) = range ((R y).val j)

open Choice in
theorem schedule_lifts [NeZero n] {U : A → Set X} (hu : Numerable U) :
    ∃ h : C(Cube n, X) → Schedule n A, Continuous h ∧
      (∀ f : C(Cube n, X), Fits U f (h f)) ∧ EqualAxisLifts U h := by
  classical
  obtain ⟨u,hu⟩ := hu
  let p := PaperWeights.weights (n := n) u
  let E : Eligibility p := ⟨PaperWeights.eligible u, PaperWeights.eligible_closed u,
    PaperWeights.eligible_lf u, PaperWeights.weights_support u⟩
  have fit (B : Finset (Slot n A)) (f : piece p E B) : RawFits U f.val (raw p E B f) :=
    raw_fits p E (f := fun z : C(Cube n, X) => z.toFun) (PaperWeights.eligible_fits u hu) f
  refine ⟨select p E, continuous_select p E, fun f =>
    (fit _ ⟨f,in_piece p E f⟩).fits, Finset (Slot n A), piece p E,
    piece_lf p E, piece_closed p E, fun f => ⟨active p f,in_piece p E f⟩, ?_⟩
  intro B
  exact ⟨shape B, chart p E B, chart_cont p E B, fun y => ⟨agree p E B y,fit B y,fun _ _ => rfl⟩⟩

/-- Theorem A. This implication pair holds even without a separate openness
hypothesis on the sets in the cover. -/
theorem theorem_A (n : ℕ) [NeZero n] (U : A → Set X) :
    Numerable U ↔ HasChoice n U := by
  constructor
  · intro hu
    obtain ⟨h,hc,hf,_⟩ := schedule_lifts (n := n) hu
    exact ⟨h,hc,hf⟩
  · rintro ⟨h,hc,hf⟩
    exact Numerable.of_subordinate (Converse.necessary_cutoff h hc hf)
end Schedules

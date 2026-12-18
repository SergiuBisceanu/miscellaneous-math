import Schedules.Glue
import Schedules.Converse

/-! The continuous Schedule Theorem and the stronger, unreduced fitting lifts.
The order of the weighted intervals is arbitrary here. Independently of this
order, the label always comes from a grid of least level among the factors. -/
noncomputable section
namespace Schedules
open Set
variable {n : ℕ} {A X : Type} [TopologicalSpace X]

def Numerable (U : A → Set X) : Prop :=
  ∃ u : PartitionOfUnity A X univ, u.IsSubordinate U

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
  obtain ⟨p,hp⟩ := Weights.exists_weights (n := n) u hu
  letI : LinearOrder (Grid n A) := linearOrderOfSTO WellOrderingRel
  have fit (B : Finset (Slot n A)) (f : piece p B) : RawFits U f.val (raw p B f) :=
    raw_fits p (f := fun z : C(Cube n, X) => z.toFun) hp f
  refine ⟨select p, continuous_select p, fun f =>
    (fit _ ⟨f,in_piece p f⟩).fits, Finset (Slot n A), piece p,
    piece_lf p, fun _ => isClosed_closure,
    fun f => ⟨active p f,in_piece p f⟩, ?_⟩
  intro B
  exact ⟨shape B, chart p B, chart_cont p B, fun y => ⟨agree p B y,fit B y,fun _ _ => rfl⟩⟩

/-- Theorem A. This implication pair holds even without a separate openness
hypothesis on the sets in the cover. -/
theorem theorem_A (n : ℕ) [NeZero n] (U : A → Set X) :
    Numerable U ↔ HasChoice n U := by
  constructor
  · intro hu
    obtain ⟨h,hc,hf,_⟩ := schedule_lifts (n := n) hu
    exact ⟨h,hc,hf⟩
  · rintro ⟨h,hc,hf⟩
    exact Converse.necessary h hc hf
end Schedules

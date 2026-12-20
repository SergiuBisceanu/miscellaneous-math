import MatrixConvolution.Exterior
import MatrixConvolution.Strips

/-! The frame in §4 is an actual exterior. We first attach the top and
bottom rows, then put the two columns down the sides of the taller block. -/
noncomputable section
namespace MatrixConvolution.Plane.FrameTest
open Classical Frames Matrices Exterior Strips

variable {X H V O K : Type} {m n p : ℕ} (D : Plane X H V O) [Field K] [Fintype X]

theorem split (ha : D.v.associative) (P : Grid m n (X → K)) (Q : Grid p n (X → K))
    (t : Summary X H V (m+1+p) n → K) :
    Exterior.read D (stitch P Q) t =
      ∑ x : D.Rect m n, ∑ y : D.Rect p n, weight D P x * weight D Q y *
        (if seam (D.record x) (D.record y) then t (D.merged (D.record x) (D.record y)) else 0) :=
  (D.cut_formula ha P Q t).symm.trans (D.algorithm (weight D P) (weight D Q) t)

theorem under (ha : D.v.associative) (P : Grid m n (X → K)) (b : D.Rect p n)
    (t : Summary X H V (m+1+p) n → K) :
    Exterior.read D (stitch P (point D b)) t =
      Exterior.read D P (fun z => if seam z (D.record b) then t (D.merged z (D.record b)) else 0) := by
  rw [split D ha]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [weight_point]
  · intro y _ h
    simp [weight_point, h]
  · simp

theorem over (ha : D.v.associative) (P : Grid m n (X → K)) (a : D.Rect p n)
    (t : Summary X H V (p+1+m) n → K) :
    Exterior.read D (stitch (point D a) P) t =
      Exterior.read D P (fun z => if seam (D.record a) z then t (D.merged (D.record a) z) else 0) := by
  rw [split D ha, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [weight_point]
  · intro y _ h
    simp [weight_point, h]
  · simp

variable (L : D.Vertical)

def band (x : D.Rect m n) (P : Grid m n (X → K)) : Grid (0+1+m+1+0) n (X → K) :=
  stitch (stitch (point D (Strips.top D L x)) P) (point D (bottom D L x))

def extend (x : D.Rect m n) (s : Summary X H V m n) : Summary X H V (0+1+m+1+0) n :=
  let r := D.merged (D.merged (D.record (Strips.top D L x)) s) (D.record (bottom D L x))
  (s.1, r.2)

def test (x : D.Rect m n) (t : Summary X H V (0+1+m+1+0) n → K)
    (s : Summary X H V m n) :=
  if (D.record x).2.1 = s.2.1 ∧ s.2.2.1 = (D.record x).2.2.1 then t (extend D L x s) else 0

theorem read_band (x : D.Rect m n) (P : Grid m n (X → K))
    (t : Summary X H V (0+1+m+1+0) n → K) :
    Exterior.read D (band D L x P) t = Exterior.read D P (test D L x t) := by
  rw [band, under D L.assoc, over D L.assoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [test, seam, merged, extend]
  rw [top_path, bottom_path, ← ite_and]
  split
  next h =>
    have et := congrFun (congrArg (fun q => q.2.1) (D.sides y)) (Fin.last n)
    have eb := congrFun (congrArg (fun q => q.2.2.1) (D.sides y)) (Fin.last n)
    have at' := congrFun (congrArg (fun q => q.2.1) (D.sides x)) (Fin.last n)
    have ab := congrFun (congrArg (fun q => q.2.2.1) (D.sides x)) (Fin.last n)
    dsimp only [sums, direct, Function.comp_apply] at et eb at' ab
    have e1 : D.v.s (D.record x).1 = D.v.s (D.record y).1 := by
      exact at'.trans ((congrArg (fun a => D.hor.scan a (Fin.last n)) h.1).trans et.symm)
    have e2 : D.v.t (D.record x).1 = D.v.t (D.record y).1 := by
      exact ab.trans ((congrArg (fun a => D.hor.scan a (Fin.last n)) h.2.symm).trans eb.symm)
    rw [top_unit, bottom_unit, e1, e2, L.unit.left, L.unit.right]
  next => rfl

variable (J : D.flip.Vertical)

def frame (x : D.Rect m n) (P : Grid m n (X → K)) :=
  turn (band D.flip J (D.transpose (padded D L x)) (turn (band D L x P)))

omit [Fintype X] in
theorem surround_frame (x : D.Rect m n) :
    Surround m n (frame (K := K) D L J x) := by
  let z := D.transpose (padded D L x)
  exact Surround.east (Surround.west (Surround.down (Surround.up Surround.hole
    (point D (Strips.top D L x))) (point D (bottom D L x)))
    (turn (point D.flip (Strips.top D.flip J z)))) (turn (point D.flip (bottom D.flip J z)))

def output (w : X) (s : Summary X H V m n) : K := if s.1 = w then 1 else 0

/-- The coefficient of the selected square after adjoining all four
identity strips is the corresponding entry of the original table. -/
theorem frame_value (x : D.Rect m n) (P : Grid m n (X → K)) :
    Exterior.read D (frame D L J x P) (output (D.record x).1) =
      D.table (weight D P) (Set.rangeFactorization D.record x) := by
  refine (read_turn D.flip (band D.flip J (D.transpose (padded D L x))
    (turn (band D L x P))) (output (D.record x).1)).trans ?_
  rw [read_band, read_turn D, read_band]
  unfold Exterior.read table total
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Subtype.val_inj]
  dsimp only [Set.rangeFactorization, test, output, swap, extend]
  rw [D.transposed, read_padded D L x]
  dsimp only [merged]
  simp only [append_eq, and_true, true_and, eq_self]
  simp only [Prod.ext_iff]
  split_ifs <;> simp only [mul_zero, mul_one] <;> tauto

/-- The direct array sum here is the same function as in Theorem A. -/
theorem read_output (P : Grid m n (X → K)) (w : X) :
    Exterior.read D P (output w) = D.brownSum P w := by
  let ok (r : Line m (D.Row n)) := D.fit (D.asGrid r)
  let e : {r : Line m (D.Row n) // ok r} ≃ D.Rect m n :=
    ⟨fun r => ⟨D.asGrid r.val, r.property⟩,
      fun x => ⟨fun i => ⟨x.val i, x.property.1 i⟩, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f (r : Line m (D.Row n)) := (∏ i, D.rowWeight P i (r i)) *
    (if ok r ∧ D.pack (D.asGrid r) (Fin.last m) (Fin.last n) = w then (1 : K) else 0)
  change _ = ∑ r, f r
  rw [← Fintype.sum_subtype_add_sum_subtype ok f]
  have zero : ∑ r : {r : Line m (D.Row n) // ¬ ok r}, f r.val = 0 := by
    exact Finset.sum_eq_zero fun r _ => by simp [f,r.property]
  rw [zero, add_zero]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro r
  simp only [f, r.property, true_and]
  rfl

variable {E : Type} [AddCommGroup E] [Module K E]

/-- One linear map for all fillings of a hole in a fixed exterior. -/
def Works (encode : Grid m n (X → K) → E) : Prop :=
  ∀ {p q : ℕ} {F : Grid m n (X → K) → Grid p q (X → K)}, Surround m n F → (m < p ∨ n < q) →
    ∃ r : E →ₗ[K] (X → K), ∀ P w, r (encode P) w = D.brownSum (F P) w

include L J

theorem attainable :
    Works D (fun P : Grid m n (X → K) => D.table (weight D P)) := by
  intro p q F h _
  choose r hr using fun w : X => linear_test D L.assoc J.assoc h (output w)
  exact ⟨LinearMap.pi r, fun P w => (hr w P).symm.trans (read_output D (F P) w)⟩

/-- Theorem B with a linear readout of the whole convolution for each
fixed exterior. The proof constructs the frame readouts from this hypothesis. -/
theorem theorem_B (encode : Grid m n (X → K) → E) (h : Works D encode) :
    (Fintype.card (D.Profiles m n) : Cardinal) ≤ Module.rank K E ∧
    (Module.rank K E = (Fintype.card (D.Profiles m n) : Cardinal) ↔
      ∃ e : E ≃ₗ[K] (D.Profiles m n → K), ∀ P, e (encode P) = D.table (weight D P)) := by
  have one (s : D.Profiles m n) :
      ∃ l : E →ₗ[K] K, ∀ P, l (encode P) = framedSum D L.unit J.unit P s := by
    obtain ⟨x, hx⟩ := Set.rangeFactorization_surjective
      (f := D.record (m := m) (n := n)) s
    obtain ⟨r, hr⟩ := h (F := frame D L J x) (surround_frame D L J x) (by omega)
    refine ⟨(LinearMap.proj (D.record x).1).comp r, fun P => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.proj_apply, hr, ← read_output, frame_value, hx, framedSum_eq]
  choose tests correct using one
  exact Frames.theorem_B D L.unit J.unit encode tests correct

end MatrixConvolution.Plane.FrameTest

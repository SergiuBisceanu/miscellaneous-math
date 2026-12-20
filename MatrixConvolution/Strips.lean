import MatrixConvolution.Frames

/-! The two rows of vertical identities in the frame of §4. -/
noncomputable section
namespace MatrixConvolution.Plane.Strips

variable {X H V O : Type} {m n : ℕ} (D : Plane X H V O) (L : D.Vertical)

def strip (a : Line n H) (ha : D.hor.Path a) : D.Rect 0 n :=
  ⟨fun _ => L.unit.id ∘ a, fun _ j => L.unAlong.path (ha j), fun _ j => Fin.elim0 j⟩

theorem strip_unit (a : Line n H) (ha : D.hor.Path a) :
    (D.record (strip D L a ha)).1 = L.unit.id (D.hor.scan a (Fin.last n)) := by
  unfold record
  rw [interchange_all (strip D L a ha).property]
  change D.v.scan (fun i => D.across (strip D L a ha).val i (Fin.last n)) 0 = _
  rw [Axis.scan_zero]
  exact (congrFun (L.unAlong.mapScan ha) (Fin.last n)).symm

variable (x : D.Rect m n)

def top : D.Rect 0 n :=
  strip D L (D.record x).2.1 (fun j => D.top.path (x.property.1 0 j))

def bottom : D.Rect 0 n :=
  strip D L (D.record x).2.2.1 (fun j => D.bot.path (x.property.1 (Fin.last m) j))

theorem top_path : (D.record (top D L x)).2.2.1 = (D.record x).2.1 :=
  funext fun j => L.unBottom ((D.record x).2.1 j)

theorem bottom_path : (D.record (bottom D L x)).2.1 = (D.record x).2.2.1 :=
  funext fun j => L.unTop ((D.record x).2.2.1 j)

theorem top_unit : (D.record (top D L x)).1 = L.unit.id (D.v.s (D.record x).1) := by
  rw [top, strip_unit]
  exact congrArg L.unit.id (congrArg (fun s => s.2.1 (Fin.last n)) (D.sides x)).symm

theorem bottom_unit : (D.record (bottom D L x)).1 = L.unit.id (D.v.t (D.record x).1) := by
  rw [bottom, strip_unit]
  exact congrArg L.unit.id (congrArg (fun s => s.2.2.1 (Fin.last n)) (D.sides x)).symm

def padded : D.Rect (0+1+m+1+0) n :=
  D.stack (D.stack (top D L x) x (top_path D L x)) (bottom D L x) (by
    rw [D.read_stack L.assoc]
    exact (bottom_path D L x).symm)

theorem read_padded :
    D.record (padded D L x) =
      D.merged (D.merged (D.record (top D L x)) (D.record x)) (D.record (bottom D L x)) := by
  rw [padded, D.read_stack L.assoc, D.read_stack L.assoc]

end MatrixConvolution.Plane.Strips

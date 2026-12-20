import MatrixConvolution.Cut
import MatrixConvolution.Frames
import MatrixConvolution.BlockProduct

/-! Any fixed sequence of extensions by strips pulls an arbitrary final
test back to a test on the original boundary table. -/
noncomputable section
namespace MatrixConvolution.Plane.Exterior
open Classical Frames Matrices

variable {X H V O K : Type} {m n p q a b : ℕ}
variable (D : Plane X H V O) [Field K] [Fintype X]

def read (P : Grid m n (X → K)) (t : Summary X H V m n → K) :=
  ∑ x : D.Rect m n, weight D P x * t (D.record x)

def Pulls (F : Grid m n (X → K) → Grid p q (X → K)) : Prop :=
  ∀ t : Summary X H V p q → K, ∃ s : Summary X H V m n → K,
    ∀ P, read D (F P) t = read D P s

theorem compose {F : Grid m n (X → K) → Grid p q (X → K)}
    {G : Grid p q (X → K) → Grid a b (X → K)}
    (h : Pulls D F) (k : Pulls D G) : Pulls D (fun P => G (F P)) := by
  intro t
  obtain ⟨s,hs⟩ := k t
  obtain ⟨r,hr⟩ := h s
  exact ⟨r,fun P => (hs (F P)).trans (hr P)⟩

theorem below (ha : D.v.associative) (Q : Grid p n (X → K)) :
    Pulls D (fun P : Grid m n (X → K) => stitch P Q) := by
  intro t
  let s (i : Summary X H V m n) :=
    ∑ j : D.Profiles p n, D.table (weight D Q) j *
      (if seam i j.val then t (D.merged i j.val) else 0)
  refine ⟨s, fun P => ?_⟩
  exact (D.cut_formula ha P Q t).symm.trans (D.sufficient (weight D P) (fun i => s i.val))

theorem above (ha : D.v.associative) (Q : Grid p n (X → K)) :
    Pulls D (fun P : Grid m n (X → K) => stitch Q P) := by
  intro t
  let s (j : Summary X H V m n) :=
    ∑ i : D.Profiles p n, D.table (weight D Q) i *
      (if seam i.val j then t (D.merged i.val j) else 0)
  refine ⟨s, fun P => ?_⟩
  refine (D.cut_formula ha Q P t).symm.trans ?_
  refine Eq.trans ?_ (D.sufficient (weight D P) (fun j => s j.val))
  dsimp only [s,weight]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def turn {α : Type} (P : Grid m n α) : Grid n m α := fun i j => P j i
def swap (s : Summary X H V m n) : Summary X V H n m :=
  (s.1, s.2.2.2.1, s.2.2.2.2, s.2.1, s.2.2.1)

theorem read_turn (P : Grid m n (X → K)) (t : Summary X V H n m → K) :
    read D.flip (turn P) t = read D P (fun s => t (swap s)) := by
  let e : D.Rect m n ≃ D.flip.Rect n m :=
    ⟨D.transpose, fun y => ⟨fun i j => y.val j i,y.property.2,y.property.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro z
  change (∏ i, ∏ j, P i j (z.val i j)) * t (swap (D.record z)) =
    (∏ j, ∏ i, P i j (z.val i j)) * t (D.flip.record (D.transpose z))
  rw [D.transposed, Finset.prod_comm]
  rfl

theorem rotated {F : Grid n m (X → K) → Grid q p (X → K)} (h : Pulls D.flip F) :
    Pulls D (fun P => turn (F (turn P))) := by
  intro t
  obtain ⟨s,hs⟩ := h (fun u => t (swap u))
  refine ⟨fun u => s (swap u),fun P => ?_⟩
  exact (read_turn D.flip (F (turn P)) t).trans ((hs (turn P)).trans (read_turn D P s))

theorem right (ha : D.h.associative) (Q : Grid m p (X → K)) :
    Pulls D (fun P : Grid m n (X → K) => beside P Q) :=
  rotated D (m := m) (n := n) (p := m) (q := n+1+p) (F := fun P => stitch P (turn Q)) (below (m := n) D.flip ha (turn Q))

theorem left (ha : D.h.associative) (Q : Grid m p (X → K)) :
    Pulls D (fun P : Grid m n (X → K) => beside Q P) :=
  rotated D (m := m) (n := n) (p := m) (q := p+1+n) (F := fun P => stitch (turn Q) P) (above (m := n) D.flip ha (turn Q))


/-- Build a fixed exterior one strip at a time, in any order. -/
inductive Surround (m n : ℕ) :
    {p q : ℕ} → (Grid m n (X → K) → Grid p q (X → K)) → Prop where
  | hole : Surround m n (fun P => P)
  | down {p q a} {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F)
      (Q : Grid a q (X → K)) : Surround m n (fun P => stitch (F P) Q)
  | up {p q a} {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F)
      (Q : Grid a q (X → K)) : Surround m n (fun P => stitch Q (F P))
  | east {p q a} {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F)
      (Q : Grid p a (X → K)) : Surround m n (fun P => beside (F P) Q)
  | west {p q a} {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F)
      (Q : Grid p a (X → K)) : Surround m n (fun P => beside Q (F P))

theorem iteration (ha : D.v.associative) (hb : D.h.associative)
    {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F) : Pulls D F := by
  induction h with
  | hole => exact fun t => ⟨t, fun _ => rfl⟩
  | @down p q a F _ Q ih =>
    exact compose D (F := F) (G := fun P => stitch P Q) ih (below (m := p) D ha Q)
  | @up p q a F _ Q ih =>
    exact compose D (F := F) (G := fun P => stitch Q P) ih (above (m := p) D ha Q)
  | @east p q a F _ Q ih =>
    exact compose D (F := F) (G := fun P => beside P Q) ih (right (n := q) D hb Q)
  | @west p q a F _ Q ih =>
    exact compose D (F := F) (G := fun P => beside Q P) ih (left (n := q) D hb Q)

def pair (s : Summary X H V m n → K) : (D.Profiles m n → K) →ₗ[K] K where
  toFun c := ∑ i, c i * s i.val
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_assoc]

theorem linear_test (ha : D.v.associative) (hb : D.h.associative)
    {F : Grid m n (X → K) → Grid p q (X → K)} (h : Surround m n F)
    (t : Summary X H V p q → K) :
    ∃ L : (D.Profiles m n → K) →ₗ[K] K, ∀ P, read D (F P) t = L (D.table (weight D P)) := by
  obtain ⟨s,hs⟩ := iteration D ha hb h t
  exact ⟨pair D s, fun P => (hs P).trans (D.sufficient (weight D P) (fun i => s i.val)).symm⟩

end MatrixConvolution.Plane.Exterior

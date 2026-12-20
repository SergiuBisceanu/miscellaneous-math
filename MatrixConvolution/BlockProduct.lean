import MatrixConvolution.Matrix
import MatrixConvolution.Cut

/-! Block multiplication, formula (3). Rows and columns of each matrix are
paths. The entries are regular matrices on the set of squares. -/
noncomputable section
namespace MatrixConvolution.Plane.Matrices
open Classical

variable {X H V O K : Type} {m n p : ℕ} (D : Plane X H V O) [Field K]

abbrev Block (n : ℕ) (K : Type) := Matrix (D.Objects n) (D.Objects n) (Matrix X X K)

/-- One boundary tuple contributes at its own row and column only, and
only in the matrix with the prescribed left and right sides. -/
def basisBlock (K : Type) [Field K] (l r : Line m V) (s : Summary X H V m n) :
    Block D n K :=
  Matrix.of fun t b =>
    if s.2.2.2.1 = l ∧ s.2.2.2.2 = r ∧ t.val = s.2.1 ∧ b.val = s.2.2.1 then
      delta K D s.1 else 0

def upper (x : D.Rect m n) : D.Objects n :=
  ⟨(D.record x).2.1,fun j => D.top.path (x.property.1 0 j)⟩
def lower (x : D.Rect m n) : D.Objects n :=
  ⟨(D.record x).2.2.1,fun j => D.bot.path (x.property.1 (Fin.last m) j)⟩

theorem basis_as_cell (s : Summary X H V m n) (l r : Line m V)
    (t b : D.Objects n) (ht : s.2.1 = t.val) (hb : s.2.2.1 = b.val) :
    basisBlock D K l r s =
      if s.2.2.2.1 = l ∧ s.2.2.2.2 = r then cell K D t b s.1 else 0 := by
  apply Matrix.ext
  intro i j
  by_cases a : s.2.2.2.1 = l <;> by_cases c : s.2.2.2.2 = r <;>
    simp [basisBlock, cell, a, c, ht, hb, Subtype.val_inj, ite_and]

theorem append_eq {α : Type} {i j : ℕ} (a b : Fin i → α) (c d : Fin j → α) :
    Fin.append a c = Fin.append b d ↔ a = b ∧ c = d := by
  constructor
  · intro h
    exact ⟨funext fun k => by simpa using congrFun h (Fin.castAdd j k),
      funext fun k => by simpa using congrFun h (Fin.natAdd i k)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem seam_match (x : D.Rect m n) (y : D.Rect p n)
    (h : lower D x = upper D y) :
    D.v.t (D.record x).1 = D.v.s (D.record y).1 := by
  have b := congrFun (congrArg (fun q => q.2.2.1) (D.sides x)) (Fin.last n)
  have t := congrFun (congrArg (fun q => q.2.1) (D.sides y)) (Fin.last n)
  exact b.trans ((congrArg (fun q : D.Objects n => D.hor.scan q.val (Fin.last n)) h).trans t.symm)

variable [Fintype X] [Fintype H] (L : D.Vertical)

include L in
theorem basisBlock_mul (l r : Line m V) (u v : Line p V)
    (i : D.Profiles m n) (j : D.Profiles p n) :
    basisBlock D K l r i.val * basisBlock D K u v j.val =
      if seam i.val j.val then
        basisBlock D K (Fin.append (m := m+1) (n := p+1) l u)
          (Fin.append (m := m+1) (n := p+1) r v) (D.merged i.val j.val)
      else 0 := by
  rcases i with ⟨_,x,rfl⟩
  rcases j with ⟨_,y,rfl⟩
  dsimp only
  rw [basis_as_cell D _ l r (upper D x) (lower D x) rfl rfl,
      basis_as_cell D _ u v (upper D y) (lower D y) rfl rfl,
      basis_as_cell D (D.merged (D.record x) (D.record y)) _ _ (upper D x) (lower D y) rfl rfl]
  have e : lower D x = upper D y ↔ seam (D.record x) (D.record y) := Subtype.ext_iff
  simp only [ite_mul, mul_ite, zero_mul, mul_zero,
    cell_mul D L _ _ _ _ _ _ (seam_match D x y), e, merged, append_eq]
  split_ifs <;> simp_all only [not_true_eq_false, and_self]

/-- The matrix M_P(l,r) is formed from the table indexed by attainable
tuples. No chosen representatives are used to define its coefficients. -/
def blockMatrix (f : Grid m n (X → K)) (l r : Line m V) : Block D n K :=
  ∑ i : D.Profiles m n, D.table (fun x => ∏ a, ∏ b, f a b (x.val a b)) i •
    basisBlock D K l r i.val

omit [Fintype H] in
theorem blockMatrix_entry (f : Grid m n (X → K)) (l r : Line m V)
    (t b : D.Objects n) :
    blockMatrix D f l r t b = ∑ i : D.Profiles m n,
      if i.val.2.2.2.1 = l ∧ i.val.2.2.2.2 = r ∧ t.val = i.val.2.1 ∧ b.val = i.val.2.2.1
      then D.table (fun x => ∏ a, ∏ b, f a b (x.val a b)) i • delta K D i.val.1 else 0 := by
  rw [blockMatrix,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply, basisBlock, Matrix.of_apply, smul_ite, smul_zero]

include L in
/-- Vertical multiplication in (3). The left and right strings of each
block can be prescribed arbitrarily. Horizontal multiplication follows on
applying the same result to the transposed plane. -/
theorem block_product (f : Grid m n (X → K)) (g : Grid p n (X → K))
    (l r : Line m V) (u v : Line p V) :
    blockMatrix D (stitch f g)
      (Fin.append (m := m+1) (n := p+1) l u)
      (Fin.append (m := m+1) (n := p+1) r v) =
    blockMatrix D f l r * blockMatrix D g u v := by
  let out (s : Summary X H V (m+1+p) n) :=
    basisBlock D K (Fin.append (m := m+1) (n := p+1) l u)
      (Fin.append (m := m+1) (n := p+1) r v) s
  rw [blockMatrix, blockMatrix, blockMatrix, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, basisBlock_mul D L]
  apply Matrix.ext
  intro t b
  apply Matrix.ext
  intro a c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (D.sufficient (fun z : D.Rect (m+1+p) n => ∏ i, ∏ j,
    stitch f g i j (z.val i j)) (fun s => out s.val t b a c)).trans ?_
  refine (D.cut_formula L.assoc f g (fun s => out s t b a c)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  by_cases e : seam i.val j.val
  · rw [if_pos e, if_pos e]
  · simp [e]

/-- The horizontal matrix N_P(t,b) uses the transposed block and the
flipped plane. The equality of composite and exchange of the four paths
under transposition are in Plane.transposed. -/
def horizontalMatrix (f : Grid n m (X → K)) (t b : Line m H) : Block D.flip n K :=
  blockMatrix D.flip (fun i j => f j i) t b

/-- Concatenation of blocks from left to right. -/
def beside {α : Type} (f : Grid n m α) (g : Grid n p α) : Grid n (m+1+p) α :=
  fun i j => stitch (fun a b => f b a) (fun a b => g b a) j i

omit [Fintype H] in
theorem horizontal_product [Fintype V] (Lh : D.flip.Vertical)
    (f : Grid n m (X → K)) (g : Grid n p (X → K))
    (t b : Line m H) (u v : Line p H) :
    horizontalMatrix D (beside f g)
      (Fin.append (m := m+1) (n := p+1) t u)
      (Fin.append (m := m+1) (n := p+1) b v) =
    horizontalMatrix D f t b * horizontalMatrix D g u v :=
  block_product D.flip Lh (fun i j => f j i) (fun i j => g j i) t b u v

omit [Fintype H] in
/-- Each coefficient of N uses exactly the same table as M, with the
roles of the horizontal and vertical paths exchanged. -/
theorem horizontal_entry (f : Grid n m (X → K)) (t b : Line m H)
    (l r : D.flip.Objects n) :
    horizontalMatrix D f t b l r = ∑ i : D.Profiles n m,
      if i.val.2.1 = t ∧ i.val.2.2.1 = b ∧ l.val = i.val.2.2.2.1 ∧ r.val = i.val.2.2.2.2
      then D.table (fun x => ∏ a, ∏ c, f a c (x.val a c)) i • delta K D.flip i.val.1 else 0 := by
  let e : D.Rect n m ≃ D.flip.Rect m n :=
    ⟨D.transpose, fun y => ⟨fun i j => y.val j i,y.property.2,y.property.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  let swap (s : Summary X H V n m) : Summary X V H m n :=
    (s.1, s.2.2.2.1, s.2.2.2.2, s.2.1, s.2.2.1)
  apply Matrix.ext
  intro a c
  let read (s : Summary X V H m n) := basisBlock D.flip K t b s l r a c
  unfold horizontalMatrix blockMatrix
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (D.flip.sufficient (fun z : D.flip.Rect m n => ∏ i, ∏ j,
    f j i (z.val i j)) (fun s => read s.val)).trans ?_
  refine Eq.trans ?_ (Eq.trans (D.sufficient (fun z : D.Rect n m => ∏ i, ∏ j,
    f i j (z.val i j)) (fun s => read (swap s.val))).symm ?_)
  · symm
    refine Fintype.sum_equiv e _ _ ?_
    intro z
    change (∏ i, ∏ j, f i j (z.val i j)) * read (swap (D.record z)) =
      (∏ j, ∏ i, f i j (z.val i j)) * read (D.flip.record (D.transpose z))
    rw [D.transposed, Finset.prod_comm]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s.val.2.1 = t ∧ s.val.2.2.1 = b ∧ l.val = s.val.2.2.2.1 ∧ r.val = s.val.2.2.2.2
    · simp only [read, swap, basisBlock, Matrix.of_apply, if_pos h, Matrix.smul_apply,
        smul_eq_mul]
    · simp only [read, swap, basisBlock, Matrix.of_apply, if_neg h, Matrix.zero_apply, mul_zero]

end MatrixConvolution.Plane.Matrices

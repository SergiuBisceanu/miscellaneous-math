import Schedules.Upper

/-! A family of boxes with the two properties of a rectangular grid
used in the induction. In particular any subfamily is allowed. -/
noncomputable section
namespace Schedules.Upper
open scoped Classical
variable {n : ℕ} {ι : Type}

/-- Any two cells can be separated by a wall missing all cell interiors. -/
structure GridWalls (D : ι → Box n) : Prop where
  positive : ∀ j, Positive (D j)
  separate : ∀ a b, a ≠ b → ∃ (i : Fin n) (c : unitInterval),
    ((D a).2 i ≤ c ∧ c ≤ (D b).1 i ∨ (D b).2 i ≤ c ∧ c ≤ (D a).1 i) ∧
    ∀ j, (D j).2 i ≤ c ∨ c ≤ (D j).1 i

/-- Unequally spaced grids with arbitrary numbers of slots per axis. -/
theorem product_walls {κ : Fin n → Type} [∀ i, LinearOrder (κ i)]
    (l r : ∀ i, κ i → unitInterval) (hp : ∀ i j, l i j < r i j)
    (hs : ∀ i a b, a < b → r i a ≤ l i b) :
    GridWalls (fun j : (i : Fin n) → κ i => (fun i => l i (j i), fun i => r i (j i))) := by
  refine ⟨fun j i => hp i (j i),?_⟩
  intro a b hab
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hw (u : κ i) (j : ∀ i, κ i) : r i (j i) ≤ r i u ∨ r i u ≤ l i (j i) := by
    rcases lt_trichotomy (j i) u with h|h|h
    · exact Or.inl ((hs i _ _ h).trans (hp i u).le)
    · exact Or.inl (h ▸ le_rfl)
    · exact Or.inr (hs i _ _ h)
  rcases lt_or_gt_of_ne hi with h|h
  · exact ⟨i,r i (a i),Or.inl ⟨le_rfl,hs i _ _ h⟩,hw _⟩
  · exact ⟨i,r i (b i),Or.inr ⟨le_rfl,hs i _ _ h⟩,hw _⟩

theorem wall_le {m : ℕ} [NeZero m] {a b : Fin m} (hab : a < b) : rightWall a ≤ leftWall b := by
  have hh : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)

theorem tile_walls {m : ℕ} [NeZero m] : GridWalls (@tile n m _) :=
  product_walls (κ := fun _ => Fin m) (fun _ => leftWall) (fun _ => rightWall)
    (fun _ j => div_lt_div_of_pos_right (lt_add_one (j.val : ℝ))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))) (fun _ _ _ h => wall_le h)

variable {D : ι → Box n}

def Interior (B : Box n) (x : Cube n) : Prop :=
  ∀ i, B.1 i < x i ∧ x i < B.2 i

theorem overlap_point {B E : Box n} (hp : Positive B) (he : Positive E) (h : Overlap B E) :
    ∃ x : Cube n, Interior E x ∧ ∀ i, B.1 i < x i ∧ x i < B.2 i := by
  have hh := (overlap_iff hp he).mp h
  choose x hlo hhi using fun i => exists_between (hh i)
  exact ⟨x, fun i => ⟨(max_lt_iff.mp (hlo i)).2, (lt_min_iff.mp (hhi i)).2⟩,
    fun i => ⟨(max_lt_iff.mp (hlo i)).1, (lt_min_iff.mp (hhi i)).1⟩⟩

theorem split_grid (w : GridWalls D) (J : Finset ι) (h : 1 < J.card) :
    ∃ (P Q : Finset ι) (i : Fin n) (c : unitInterval),
      P.Nonempty ∧ Q.Nonempty ∧ P ∪ Q = J ∧ P.card + Q.card = J.card ∧
      (∀ j ∈ P, ∀ x : Cube n, Interior (D j) x → x i < c) ∧
      (∀ j ∈ Q, ∀ x : Cube n, Interior (D j) x → c < x i) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  obtain ⟨i,c,hab',hw⟩ := w.separate a b hab
  obtain ⟨u,hu,v,hv,hl,hr⟩ : ∃ u ∈ J, ∃ v ∈ J, (D u).2 i ≤ c ∧ c ≤ (D v).1 i :=
    hab'.elim (fun h => ⟨a,ha,b,hb,h⟩) (fun h => ⟨b,hb,a,ha,h⟩)
  let P := J.filter (fun j => (D j).2 i ≤ c)
  let Q := J.filter (fun j => c ≤ (D j).1 i)
  have he : P ∪ Q = J := by
    ext j
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hj =>
      (hw j).imp (fun h => ⟨hj,h⟩) (fun h => ⟨hj,h⟩)⟩
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun j hp hq =>
    (w.positive j i).not_ge ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2)
  refine ⟨P,Q,i,c,⟨u,Finset.mem_filter.mpr ⟨hu,hl⟩⟩,
    ⟨v,Finset.mem_filter.mpr ⟨hv,hr⟩⟩,he,?_,?_,?_⟩
  · rw [← Finset.card_union_of_disjoint hd, he]
  · exact fun _ hj _ hx => (hx i).2.trans_le (Finset.mem_filter.mp hj).2
  · exact fun _ hj _ hx => (Finset.mem_filter.mp hj).2.trans_lt (hx i).1

end Schedules.Upper

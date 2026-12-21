import Clusters.Geometry

/-!
Certificates for triangle extension. The distance matrix and the two extrema
are supplied as hints. All checks on them use integer arithmetic.
-/
namespace Clusters

abbrev Shape := ℕ × ℕ × ℕ

/-- Sort the three sides and divide by their common gcd. -/
def normalizeShape (x y z : ℕ) : Shape :=
  let g := Nat.gcd x (Nat.gcd y z)
  let l := min x y
  let h := max x y
  (min l z / g, min h (max l z) / g, max h z / g)

structure Witness where
  p : Fin 7 → Point
  d : Fin 7 → Fin 7 → ℕ
  lo : ℕ
  hi : ℕ
  idx : Fin 5 → ℕ

/-- The first triple gives the base, the others attach one new vertex each. -/
def starTriple : Fin 5 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 2), (0, 2, 3), (0, 2, 4), (0, 1, 5), (0, 1, 6)]

def Witness.shape (w : Witness) (t : Fin 5) : Shape :=
  let (i, j, k) := starTriple t
  normalizeShape (w.d i j) (w.d i k) (w.d j k)

private def after (i : Fin 7) (f : Fin 7 → Bool) : Bool :=
  (List.finRange 7).all fun j => if i < j then f j else true

private def attained (w : Witness) (r : ℕ) : Bool :=
  (List.finRange 7).any fun i =>
    (List.finRange 7).any fun j => decide (i < j) && (w.d i j == r)

private def checkPair (w : Witness) (i j : Fin 7) : Bool :=
  (w.d i j == w.d j i) && decide (w.lo ≤ w.d i j) && decide (w.d i j ≤ w.hi) &&
    (sq (w.p i) (w.p j) == (w.d i j : ℤ)^2)

/-- Increasing indices visit each unordered pair, triple, and quadruple once. -/
def check (library : List Shape) (w : Witness) : Bool :=
  decide (0 < w.lo) && attained w w.lo && attained w w.hi &&
  ((List.finRange 7).all fun i =>
    (w.d i i == 0) && after i fun j =>
      checkPair w i j && after j fun k =>
        (area (w.p i) (w.p j) (w.p k) != 0) && after k fun l =>
          cyclic (w.p i) (w.p j) (w.p k) (w.p l) != 0) &&
  ((List.finRange 5).all fun t =>
    decide (w.idx 0 ≤ w.idx t) && (library[w.idx t]? == some (w.shape t)))

/-- Compare the two ratios of extreme lengths by cross multiplication. -/
def separated (x y : Witness) : Bool :=
  x.hi * y.lo != y.hi * x.lo

noncomputable def pairwiseSeparated : List Witness → Bool
  | [] => true
  | x :: xs => xs.all (separated x) && pairwiseSeparated xs

noncomputable def checkAll (library : List Shape) (ws : List Witness) : Bool :=
  ws.all (check library) && pairwiseSeparated ws

/-- Interpret the lattice coordinates in the real Euclidean plane. -/
noncomputable def Witness.realPoint (w : Witness) (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(w.p i).x, (w.p i).y]

noncomputable def Witness.length (w : Witness) (i j : Fin 7) : ℝ :=
  dist (w.realPoint i) (w.realPoint j)

theorem Witness.length_eq_sqrt (w : Witness) (i j : Fin 7) :
    w.length i j = Real.sqrt (sq (w.p i) (w.p j) : ℝ) := by
  simp [Witness.length, EuclideanSpace.dist_eq, realPoint, Fin.sum_univ_two,
    Real.dist_eq, sq_abs, sq]

/-- The facts certified by one successful check. -/
structure Valid (library : List Shape) (w : Witness) : Prop where
  lo_pos : 0 < w.lo
  length_eq : ∀ i j, w.length i j = (w.d i j : ℝ)
  bounds : ∀ i j, i ≠ j → (w.lo : ℝ) ≤ w.length i j ∧ w.length i j ≤ (w.hi : ℝ)
  minimum : ∃ i j, i < j ∧ w.length i j = (w.lo : ℝ)
  maximum : ∃ i j, i < j ∧ w.length i j = (w.hi : ℝ)
  injective : Function.Injective w.realPoint
  no_line : ∀ (i j k : Fin 7), i < j → j < k →
    ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
      ¬ (OnLine a b c (w.p i) ∧ OnLine a b c (w.p j) ∧ OnLine a b c (w.p k))
  no_circle : ∀ (i j k l : Fin 7), i < j → j < k → k < l →
    ∀ x y r : ℝ, ¬ (OnCircle x y r (w.p i) ∧ OnCircle x y r (w.p j) ∧
      OnCircle x y r (w.p k) ∧ OnCircle x y r (w.p l))
  lookup : ∀ t : Fin 5, w.idx 0 ≤ w.idx t ∧ library[w.idx t]? = some (w.shape t)

private theorem after_true {i : Fin 7} {f : Fin 7 → Bool} :
    after i f = true ↔ ∀ j, i < j → f j = true := by
  simp only [after, List.all_eq_true, List.mem_finRange, forall_const]
  apply forall_congr'
  intro j
  by_cases h : i < j <;> simp [h]

private theorem attained_true {w : Witness} {r : ℕ} :
    attained w r = true ↔ ∃ i j, i < j ∧ w.d i j = r := by
  simp [attained, List.mem_finRange]

theorem check_sound {library : List Shape} {w : Witness}
    (h : check library w = true) : Valid library w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, attained_true, List.all_eq_true,
    List.mem_finRange, forall_const, after_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hlo, hmin⟩, hmax⟩, hg⟩, hlookup⟩ := h
  have pair (i j : Fin 7) (hij : i < j) :
      ((w.d i j = w.d j i ∧ w.lo ≤ w.d i j) ∧ w.d i j ≤ w.hi) ∧
        sq (w.p i) (w.p j) = (w.d i j : ℤ)^2 := by
    simpa only [checkPair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using
      ((hg i).2 j hij).1
  have len (i j : Fin 7) (hij : i < j) : w.length i j = (w.d i j : ℝ) := by
    rw [Witness.length_eq_sqrt]
    exact sqrt_sq_eq (pair i j hij).2
  have hall (i j : Fin 7) : w.length i j = (w.d i j : ℝ) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact len i j hij
    · simp [Witness.length, (hg i).1]
    · rw [← (pair j i hji).1.1.1, ← len j i hji]
      exact dist_comm _ _
  have bnd (i j : Fin 7) (hij : i ≠ j) :
      (w.lo : ℝ) ≤ w.length i j ∧ w.length i j ≤ (w.hi : ℝ) := by
    rw [hall]
    have hn : w.lo ≤ w.d i j ∧ w.d i j ≤ w.hi := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(pair i j hlt).1.1.2, (pair i j hlt).1.2⟩
      · rw [← (pair j i hgt).1.1.1]
        exact ⟨(pair j i hgt).1.1.2, (pair j i hgt).1.2⟩
    exact_mod_cast hn
  refine ⟨hlo, hall, bnd, ?_, ?_, ?_, ?_, ?_, hlookup⟩
  · obtain ⟨i, j, hij, he⟩ := hmin
    exact ⟨i, j, hij, by rw [hall, he]⟩
  · obtain ⟨i, j, hij, he⟩ := hmax
    exact ⟨i, j, hij, by rw [hall, he]⟩
  · intro i j he
    by_contra hij
    have hp : (0 : ℝ) < w.length i j :=
      lt_of_lt_of_le (by exact_mod_cast hlo) (bnd i j hij).1
    simp [Witness.length, he] at hp
  · intro i j k hij hjk a b c hab
    exact not_onLine ((((hg i).2 j hij).2 k hjk).1) hab
  · intro i j k l hij hjk hkl x y r
    exact not_onCircle ((((hg i).2 j hij).2 k hjk).2 l hkl)

theorem Valid.d_pos {library : List Shape} {w : Witness} (h : Valid library w)
    {i j : Fin 7} (hij : i ≠ j) : 0 < w.d i j := by
  have hp := (h.bounds i j hij).1
  rw [h.length_eq] at hp
  exact lt_of_lt_of_le h.lo_pos (by exact_mod_cast hp)

theorem Valid.index_lt {library : List Shape} {w : Witness} (h : Valid library w)
    (t : Fin 5) : w.idx t < library.length := by
  exact (List.getElem?_eq_some_iff.mp (h.lookup t).2).choose

theorem Valid.shape_at {library : List Shape} {w : Witness} (h : Valid library w)
    (t : Fin 5) : library[w.idx t]'(h.index_lt t) = w.shape t := by
  exact (List.getElem?_eq_some_iff.mp (h.lookup t).2).choose_spec

/-- A similarity must induce a permutation and multiply every distance by
the same positive constant. Reflections are included. -/
def Similar (x y : Witness) : Prop :=
  ∃ (e : Equiv.Perm (Fin 7)) (r : ℝ), 0 < r ∧
    ∀ i j, y.length (e i) (e j) = r * x.length i j

/-- The extrema scale together, even though their attaining pairs may
have different indices in the two certificates. -/
theorem Similar.extrema {lx ly : List Shape} {x y : Witness}
    (h : Similar x y) (hx : Valid lx x) (hy : Valid ly y) :
    ∃ r : ℝ, 0 < r ∧ (y.lo : ℝ) = r * x.lo ∧ (y.hi : ℝ) = r * x.hi := by
  obtain ⟨e, r, hr, hscale⟩ := h
  have forward (i j : Fin 7) (hij : i ≠ j) :
      (y.lo : ℝ) ≤ r * x.length i j ∧ r * x.length i j ≤ y.hi := by
    rw [← hscale]
    exact hy.bounds _ _ (e.injective.ne hij)
  have backward (i j : Fin 7) (hij : i ≠ j) :
      r * x.lo ≤ y.length i j ∧ y.length i j ≤ r * x.hi := by
    obtain ⟨l, u⟩ := hx.bounds _ _ (e.symm.injective.ne hij)
    have he := hscale (e.symm i) (e.symm j)
    rw [e.apply_symm_apply, e.apply_symm_apply] at he
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left l hr.le, mul_le_mul_of_nonneg_left u hr.le⟩
  refine ⟨r, hr, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨i, j, hij, he⟩ := hx.minimum
    rw [← he]
    exact (forward i j hij.ne).1
  · obtain ⟨i, j, hij, he⟩ := hy.minimum
    rw [← he]
    exact (backward i j hij.ne).1
  · obtain ⟨i, j, hij, he⟩ := hy.maximum
    rw [← he]
    exact (backward i j hij.ne).2
  · obtain ⟨i, j, hij, he⟩ := hx.maximum
    rw [← he]
    exact (forward i j hij.ne).2

theorem separated_sound {lx ly : List Shape} {x y : Witness}
    (hx : Valid lx x) (hy : Valid ly y) (h : separated x y = true) : ¬ Similar x y := by
  intro hs
  obtain ⟨r, _, hlo, hhi⟩ := hs.extrema hx hy
  have he : (x.hi : ℝ) * y.lo = (y.hi : ℝ) * x.lo := by rw [hlo, hhi]; ring
  exact (bne_iff_ne.mp h) (by exact_mod_cast he)

theorem pairwiseSeparated_sound {library : List Shape} {ws : List Witness}
    (hv : ∀ w ∈ ws, Valid library w) (h : pairwiseSeparated ws = true) :
    ws.Pairwise (fun x y => ¬ Similar x y) := by
  induction ws with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    have htail : ∀ y ∈ xs, Valid library y :=
      fun y hy => hv y (List.mem_cons_of_mem _ hy)
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail ht⟩
    intro y hy
    exact separated_sound (hv x List.mem_cons_self) (htail y hy) (List.all_eq_true.mp hs y hy)

theorem checkAll_sound {library : List Shape} {ws : List Witness}
    (h : checkAll library ws = true) :
    (∀ w ∈ ws, Valid library w) ∧ ws.Pairwise (fun x y => ¬ Similar x y) := by
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  have hv : ∀ w ∈ ws, Valid library w := fun w hw => check_sound (List.all_eq_true.mp hc w hw)
  exact ⟨hv, pairwiseSeparated_sound hv hs⟩

end Clusters

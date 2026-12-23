import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Basic

/-!
# The binary matrix grid

Matrices are pairs of columns. Over the binary field additive automorphisms
are exactly linear automorphisms. The three nonzero columns label the rows
and columns of the grid of rank-one matrices.
-/

namespace GridTower.Grid

abbrev I := Fin 3
abbrev W := Fin 2 × Fin 2
abbrev V := W × W
abbrev L := AddAut V
abbrev S := Equiv.Perm I

def vec (i : I) : W :=
  if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

/-- The outer product of the vectors with labels i and j. -/
def cell (i j : I) : V :=
  if j = 0 then (vec i, 0) else if j = 1 then (0, vec i) else (vec i, vec i)

def OnGrid (x : V) : Prop := ∃ i j, x = cell i j

theorem cell_inj : ∀ i j k l, cell i j = cell k l ↔ i = k ∧ j = l := by
  decide

theorem cell_ne : ∀ i j, cell i j ≠ 0 := by decide

theorem decompose :
    ∀ x : V, x = 0 ∨ (∃ i j, x = cell i j) ∨ ∃ i k, i ≠ k ∧ x = (vec i, vec k) := by
  decide

/-- Two distinct cells share a row or column exactly when their sum has rank one. -/
theorem grid_sum : ∀ i j k l, (cell i j + cell k l = 0 ∨
    ∃ a b, cell i j + cell k l = cell a b) ↔ i = k ∨ j = l := by
  decide

/-- Left multiplication, permuting the three nonzero column vectors. -/
def A : Subgroup L where
  carrier := {g | ∃ s : S, ∀ i j, g (cell i j) = cell (s i) j}
  one_mem' := ⟨1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, fun i j => by rw [AddAut.mul_apply, ht, hs]; rfl⟩
  inv_mem' := by
    rintro g ⟨s, hs⟩
    refine ⟨s⁻¹, fun i j => g.injective ?_⟩
    rw [AddAut.inv_apply_self, hs, Equiv.Perm.apply_inv_self]

/-- Independent permutations of rows and columns. -/
def B : Subgroup L where
  carrier := {g | ∃ s t : S, ∀ i j, g (cell i j) = cell (s i) (t j)}
  one_mem' := ⟨1, 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨s, t, hg⟩ ⟨u, v, hh⟩
    exact ⟨s * u, t * v, fun i j => by rw [AddAut.mul_apply, hh, hg]; rfl⟩
  inv_mem' := by
    rintro g ⟨s, t, hg⟩
    refine ⟨s⁻¹, t⁻¹, fun i j => g.injective ?_⟩
    rw [AddAut.inv_apply_self, hg, Equiv.Perm.apply_inv_self, Equiv.Perm.apply_inv_self]

/-- Linear stabilizer of the rank-one grid. -/
def C : Subgroup L where
  carrier := {g | ∀ x, OnGrid (g x) ↔ OnGrid x}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hg hh x => (hg _).trans (hh x)
  inv_mem' := by
    intro g hg x
    simpa only [AddAut.inv_apply_self] using (hg (g⁻¹ x)).symm

def transpose : L :=
  let flip : V → V := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  ⟨⟨flip, flip, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem transpose_cell : ∀ i j, transpose (cell i j) = cell j i := by decide

@[simp] theorem transpose_inv : transpose⁻¹ = transpose := rfl
@[simp] theorem transpose_sq : transpose * transpose = 1 := by
  exact inv_mul_cancel transpose

private def switch (a b : I) : AddAut W :=
  ⟨Equiv.swap (vec a) (vec b),
    (by decide : ∀ i j (x y : W), Equiv.swap (vec i) (vec j) (x + y) =
      Equiv.swap (vec i) (vec j) x + Equiv.swap (vec i) (vec j) y) a b⟩

/-- The diagonal action on the two columns of a transposition of nonzero vectors. -/
def swapRows (a b : I) : L := (switch a b).prodCongr (switch a b)

theorem swapRows_cell : ∀ a b i j, swapRows a b (cell i j) =
    cell (Equiv.swap a b i) j := by decide

theorem swapRows_mem (a b : I) : swapRows a b ∈ A :=
  ⟨Equiv.swap a b, swapRows_cell a b⟩

theorem A_le_B : A ≤ B := by
  rintro g ⟨s, hs⟩
  exact ⟨s, 1, hs⟩

private theorem preserves {H : Subgroup L}
    (h : ∀ g ∈ H, ∀ i j, OnGrid (g (cell i j))) : H ≤ C := by
  have f : ∀ g ∈ H, ∀ x, OnGrid x → OnGrid (g x) := by
    rintro g hg _ ⟨i, j, rfl⟩
    exact h g hg i j
  intro g hg
  change ∀ x, OnGrid (g x) ↔ OnGrid x
  intro x
  refine ⟨fun hx => ?_, f _ hg x⟩
  simpa only [AddAut.apply_inv_self] using f _ (H.inv_mem hg) _ hx

theorem B_le_C : B ≤ C := by
  apply preserves
  rintro g ⟨s, t, hg⟩ i j
  exact ⟨_, _, hg i j⟩

theorem transpose_mem : transpose ∈ C := by
  have f : ∀ x, OnGrid x → OnGrid (transpose x) := by
    rintro _ ⟨i, j, rfl⟩
    exact ⟨_, _, transpose_cell i j⟩
  change ∀ x, OnGrid (transpose x) ↔ OnGrid x
  exact fun x => ⟨f (transpose x), f x⟩

/-! ## The automorphisms of the rook graph -/

private def RookMap (p : I → I → I × I) : Prop :=
  (∀ i j k l, p i j = p k l → i = k ∧ j = l) ∧
  ∀ i j k l, ((p i j).1 = (p k l).1 ∨ (p i j).2 = (p k l).2) ↔ i = k ∨ j = l

private theorem straight (p : I → I → I × I) (hp : RookMap p)
    (h : (p 0 0).1 = (p 0 1).1) :
    ∃ s t : S, ∀ i j, p i j = (s i, t j) := by
  have row : ∀ j, (p 0 j).1 = (p 0 0).1 := by
    intro j
    rcases (hp.2 0 j 0 0).mpr (.inl rfl) with h₀ | h₀
    · exact h₀
    rcases (hp.2 0 j 0 1).mpr (.inl rfl) with h₁ | h₁
    · exact h₁.trans h.symm
    exact absurd (hp.1 0 0 0 1 (Prod.ext h (h₀.symm.trans h₁))).2 (by decide)
  have col : ∀ i j, (p i j).2 = (p 0 j).2 := by
    intro i j
    by_cases hi : i = 0
    · exact congrArg (fun a => (p a j).2) hi
    rcases (hp.2 i j 0 j).mpr (.inr rfl) with hj | hj
    · obtain ⟨k, hk⟩ := (by decide : ∀ j : I, ∃ k, j ≠ k) j
      exact False.elim (((hp.2 i j 0 k).mp
        (.inl (hj.trans ((row j).trans (row k).symm)))).elim hi hk)
    · exact hj
  have line : ∀ i j, (p i j).1 = (p i 0).1 := by
    intro i j
    rcases (hp.2 i j i 0).mpr (.inl rfl) with hj | hj
    · exact hj
    have e := (col i j).symm.trans (hj.trans (col i 0))
    rw [(hp.1 0 j 0 0 (Prod.ext (row j) e)).2]
  have hs : Function.Injective (fun i => (p i 0).1) := by
    intro i k hik
    exact (hp.1 i 0 k 0 (Prod.ext hik ((col i 0).trans (col k 0).symm))).1
  have ht : Function.Injective (fun j => (p 0 j).2) := by
    intro j l hjl
    exact (hp.1 0 j 0 l (Prod.ext ((row j).trans (row l).symm) hjl)).2
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hs),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ht),
    fun i j => Prod.ext (line i j) (col i j)⟩

private theorem rook_classification (p : I → I → I × I) (hp : RookMap p) :
    (∃ s t : S, ∀ i j, p i j = (s i, t j)) ∨
    (∃ s t : S, ∀ i j, p i j = (s j, t i)) := by
  rcases (hp.2 0 0 0 1).mpr (.inl rfl) with h | h
  · exact .inl (straight p hp h)
  let q := fun i j => (p i j).swap
  have hq : RookMap q := by
    refine ⟨fun i j k l he => hp.1 i j k l (congrArg Prod.swap he), ?_⟩
    exact fun i j k l => or_comm.trans (hp.2 i j k l)
  obtain ⟨s, t, ht⟩ := straight q hq h
  exact .inr ⟨t, s, fun i j => congrArg Prod.swap (ht i j)⟩

theorem mem_C_iff (g : L) : g ∈ C ↔ ∀ x, OnGrid (g x) ↔ OnGrid x := Iff.rfl

private theorem map_grid_sum {g : L} (hg : g ∈ C) (x y : V) :
    (g x + g y = 0 ∨ OnGrid (g x + g y)) ↔ x + y = 0 ∨ OnGrid (x + y) := by
  rw [← map_add, (mem_C_iff g).mp hg, map_eq_zero_iff g g.injective]

/-- Every linear stabilizer acts by independent permutations, possibly after transpose. -/
theorem classify {g : L} (hg : g ∈ C) : g ∈ B ∨ g * transpose ∈ B := by
  have lift : ∀ i j, ∃ x : I × I, g (cell i j) = cell x.1 x.2 := by
    intro i j
    obtain ⟨k, l, e⟩ := ((mem_C_iff g).mp hg _).mpr ⟨i, j, rfl⟩
    exact ⟨(k, l), e⟩
  choose p hp using lift
  have rook : RookMap p := by
    constructor
    · intro i j k l e
      apply (cell_inj i j k l).mp
      apply g.injective
      rw [hp, hp, e]
    · intro i j k l
      have h := map_grid_sum hg (cell i j) (cell k l)
      rw [hp, hp] at h
      exact (grid_sum _ _ _ _).symm.trans (h.trans (grid_sum i j k l))
  rcases rook_classification p rook with ⟨s, t, h⟩ | ⟨s, t, h⟩
  · exact .inl ⟨s, t, fun i j => by rw [hp, h]⟩
  · exact .inr ⟨s, t, fun i j => by rw [AddAut.mul_apply, transpose_cell, hp, h]⟩

/-! ## The large orbit and the last two normalizers -/

theorem transpose_conj {g : L} (hg : g ∈ B) : transpose * g * transpose ∈ B := by
  obtain ⟨s, t, h⟩ := hg
  refine ⟨t, s, fun i j => ?_⟩
  rw [AddAut.mul_apply, AddAut.mul_apply, transpose_cell, h, transpose_cell]

theorem C_le_normalizer_B : C ≤ B.normalizer := by
  have ht : transpose ∈ B.normalizer := by
    refine Subgroup.mem_normalizer_iff.mpr (fun g => ?_)
    rw [transpose_inv]
    refine ⟨transpose_conj, fun h => ?_⟩
    simpa only [← mul_assoc, transpose_sq, one_mul, mul_one, mul_assoc g] using
      transpose_conj h
  intro g hg
  rcases classify hg with h | h
  · exact Subgroup.le_normalizer h
  · have h' := B.normalizer.mul_mem (Subgroup.le_normalizer h) ht
    simpa only [mul_assoc, transpose_sq, mul_one] using h'

theorem transitive (i j k l : I) : ∃ h ∈ B, h (cell i j) = cell k l := by
  refine ⟨swapRows i k * (transpose * swapRows j l * transpose),
    B.mul_mem (A_le_B (swapRows_mem i k)) (transpose_conj (A_le_B (swapRows_mem j l))), ?_⟩
  simp only [AddAut.mul_apply, transpose_cell, swapRows_cell, Equiv.swap_apply_left]

/-- Two nine-element subsets cannot be disjoint in a space of size sixteen. -/
private theorem meet_grid (g : L) : ∃ i j, OnGrid (g (cell i j)) := by
  let f : I × I → V := fun x => cell x.1 x.2
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext ((cell_inj _ _ _ _).mp he).1 ((cell_inj _ _ _ _).mp he).2
  let s := Finset.univ.image f
  let t := Finset.univ.image (g ∘ f)
  have hs : s.card = 9 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod]
    rfl
  have ht : t.card = 9 := by
    rw [Finset.card_image_of_injective _ (g.injective.comp hf), Finset.card_univ,
      Fintype.card_prod]
    rfl
  have hcard : Fintype.card V = 16 := by
    simp only [V, W, Fintype.card_prod, Fintype.card_fin]
  have h : (s ∩ t).Nonempty := by
    apply Finset.card_pos.mp
    have hu := Finset.card_le_univ (s ∪ t)
    rw [hcard] at hu
    have hi := Finset.card_union_add_card_inter s t
    omega
  obtain ⟨x, hx⟩ := h
  obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxs
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxt
  exact ⟨b.1, b.2, a.1, a.2, hb.trans ha.symm⟩

private theorem large_orbit {H : Subgroup L} (hB : B ≤ H) (hC : H ≤ C) :
    H.normalizer ≤ C := by
  apply preserves
  intro g hg k l
  obtain ⟨i, j, h⟩ := meet_grid g
  obtain ⟨f, hf, he⟩ := transitive i j k l
  have h' := hC ((Subgroup.mem_normalizer_iff.mp hg f).mp (hB hf))
  have hm := ((mem_C_iff _).mp h' _).mpr h
  simpa only [AddAut.mul_apply, AddAut.apply_inv_self, he] using hm

theorem normalizer_B : B.normalizer = C :=
  le_antisymm (large_orbit le_rfl B_le_C) C_le_normalizer_B

theorem normalizer_C : C.normalizer = C :=
  le_antisymm (large_orbit B_le_C le_rfl) Subgroup.le_normalizer

/-! ## Detecting rank one by the stabilizer in the left factor -/

theorem columns : ∀ i k, (vec i, vec k) = cell i 0 + cell k 1 := by decide

private theorem fixed_off_grid {g : L} (hg : g ∈ A) {x : V}
    (hne : x ≠ 0) (hoff : ¬ OnGrid x) (hfix : g x = x) : g = 1 := by
  obtain ⟨s, hs⟩ := hg
  have act : ∀ i k, g (vec i, vec k) = (vec (s i), vec (s k)) := by
    intro i k
    rw [columns, map_add, hs, hs, ← columns]
  rcases decompose x with h | h | ⟨i, k, hik, rfl⟩
  · exact (hne h).elim
  · exact (hoff h).elim
  rw [act] at hfix
  have hv : ∀ a b, vec a = vec b → a = b := by decide
  have hi := hv _ _ (Prod.mk.inj hfix).1
  have hk := hv _ _ (Prod.mk.inj hfix).2
  have eq : ∀ j, s j = j := by
    intro j
    by_cases hji : j = i
    · exact hji ▸ hi
    by_cases hjk : j = k
    · exact hjk ▸ hk
    have h₁ : s j ≠ i := fun e => hji (s.injective (e.trans hi.symm))
    have h₂ : s j ≠ k := fun e => hjk (s.injective (e.trans hk.symm))
    exact (by decide : ∀ a b c d : I, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d = c)
      i k j (s j) hik hji hjk h₁ h₂
  apply AddEquiv.ext
  intro y
  rcases decompose y with rfl | ⟨a, b, rfl⟩ | ⟨a, b, _, rfl⟩
  · exact map_zero g
  · rw [hs, eq]; rfl
  · rw [act, eq, eq]; rfl

theorem swapRows_ne {a b : I} (hab : a ≠ b) : swapRows a b ≠ 1 := by
  intro e
  have h := swapRows_cell a b a 0
  rw [e, AddAut.one_apply, Equiv.swap_apply_left] at h
  exact hab ((cell_inj _ _ _ _).mp h).1

theorem grid_stabilizer (x : V) :
    OnGrid x ↔ x ≠ 0 ∧ ∃ g ∈ A, g ≠ 1 ∧ g x = x := by
  constructor
  · rintro ⟨i, j, rfl⟩
    obtain ⟨a, b, hab, ha, hb⟩ :=
      (by decide : ∀ i : I, ∃ a b, a ≠ b ∧ i ≠ a ∧ i ≠ b) i
    refine ⟨cell_ne i j, swapRows a b, swapRows_mem a b, swapRows_ne hab, ?_⟩
    rw [swapRows_cell, Equiv.swap_apply_of_ne_of_ne ha hb]
  · rintro ⟨hne, g, hg, h, hfix⟩
    by_contra hoff
    exact h (fixed_off_grid hg hne hoff hfix)

theorem normalizer_A_le_C : A.normalizer ≤ C := by
  apply preserves
  intro g hg i j
  obtain ⟨hne, f, hf, hne', he⟩ := (grid_stabilizer (cell i j)).mp ⟨i, j, rfl⟩
  refine (grid_stabilizer _).mpr ⟨(map_ne_zero_iff g g.injective).mpr hne,
    g * f * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg f).mp hf, ?_, ?_⟩
  · intro e
    apply hne'
    have h := congrArg (fun y => g⁻¹ * y * g) e
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one, mul_assoc f] using h
  · rw [AddAut.mul_apply, AddAut.apply_inv_self, AddAut.mul_apply, he]

private theorem conjugate_left {g f : L} (hg : g ∈ B) (hf : f ∈ A) :
    g * f * g⁻¹ ∈ A := by
  obtain ⟨s, t, h⟩ := hg
  obtain ⟨u, h'⟩ := hf
  have hinv : ∀ i j, g⁻¹ (cell i j) = cell (s⁻¹ i) (t⁻¹ j) := by
    intro i j
    apply g.injective
    rw [AddAut.inv_apply_self, h, Equiv.Perm.apply_inv_self, Equiv.Perm.apply_inv_self]
  refine ⟨s * u * s⁻¹, fun i j => ?_⟩
  rw [AddAut.mul_apply, hinv, AddAut.mul_apply, h', h, Equiv.Perm.apply_inv_self]
  rfl

theorem B_le_normalizer_A : B ≤ A.normalizer := by
  intro g hg
  refine Subgroup.mem_normalizer_iff.mpr (fun f => ⟨conjugate_left hg, fun h => ?_⟩)
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one, mul_assoc f] using
    conjugate_left (B.inv_mem hg) h

theorem transpose_not_normalizer_A : transpose ∉ A.normalizer := by
  intro h
  obtain ⟨s, hs⟩ := (Subgroup.mem_normalizer_iff.mp h _).mp (swapRows_mem 0 1)
  have he := hs 0 0
  simp only [AddAut.mul_apply, transpose_inv, transpose_cell, swapRows_cell,
    Equiv.swap_apply_left] at he
  exact absurd ((cell_inj _ _ _ _).mp he).2 (by decide)

theorem normalizer_A : A.normalizer = B := by
  refine le_antisymm ?_ B_le_normalizer_A
  intro g hg
  rcases classify (normalizer_A_le_C hg) with h | h
  · exact h
  · apply False.elim
    apply transpose_not_normalizer_A
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
      A.normalizer.mul_mem (A.normalizer.inv_mem hg) (B_le_normalizer_A h)

/-- The grid contains a basis and determines each linear map. -/
theorem ext_cell {g h : L} (he : ∀ i j, g (cell i j) = h (cell i j)) : g = h := by
  apply AddEquiv.ext
  intro x
  rcases decompose x with rfl | ⟨i, j, rfl⟩ | ⟨i, k, _, rfl⟩
  · rw [map_zero, map_zero]
  · exact he i j
  · rw [columns, map_add, map_add, he, he]

/-! ## Recovering the linear groups and their orders -/

private def extend (a b : I) (x : W) : W :=
  (if x.1 = 0 then 0 else vec a) + (if x.2 = 0 then 0 else vec b)

private theorem extend_add : ∀ a b (x y : W),
    extend a b (x + y) = extend a b x + extend a b y := by decide

private theorem extend_inj : ∀ a b, a ≠ b → ∀ x y, extend a b x = extend a b y → x = y := by
  decide

noncomputable section

/-- All six permutations of the nonzero vectors lift to linear automorphisms. -/
def vectorPerm (s : S) : AddAut W :=
  ⟨Equiv.ofBijective (extend (s 0) (s 1)) (Finite.injective_iff_bijective.mp
    (fun x y => extend_inj _ _ (s.injective.ne (by decide)) x y)), extend_add _ _⟩

theorem vectorPerm_vec (s : S) (i : I) : vectorPerm s (vec i) = vec (s i) := by
  have h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ j,
      extend a b (vec j) = vec (if j = 0 then a else if j = 1 then b else c) := by
    decide
  have e : (if i = 0 then s 0 else if i = 1 then s 1 else s 2) = s i := by
    rcases (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;> rfl
  change extend (s 0) (s 1) (vec i) = _
  rw [h _ _ (s 2) (s.injective.ne (by decide)) (s.injective.ne (by decide))
    (s.injective.ne (by decide)), e]

def left (s : S) : L := (vectorPerm s).prodCongr (vectorPerm s)

def right (s : S) : L := transpose * left s * transpose

def sides (s t : S) : L := left s * right t

theorem left_cell (s : S) (i j : I) : left s (cell i j) = cell (s i) j := by
  rcases (by decide : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
  · change (vectorPerm s (vec i), vectorPerm s 0) = (vec (s i), 0)
    rw [vectorPerm_vec, map_zero]
  · change (vectorPerm s 0, vectorPerm s (vec i)) = (0, vec (s i))
    rw [vectorPerm_vec, map_zero]
  · change (vectorPerm s (vec i), vectorPerm s (vec i)) = (vec (s i), vec (s i))
    rw [vectorPerm_vec]

theorem right_cell (s : S) (i j : I) : right s (cell i j) = cell i (s j) := by
  rw [right, AddAut.mul_apply, AddAut.mul_apply, transpose_cell, left_cell, transpose_cell]

theorem sides_cell (s t : S) (i j : I) : sides s t (cell i j) = cell (s i) (t j) := by
  rw [sides, AddAut.mul_apply, right_cell, left_cell]

theorem left_mem (s : S) : left s ∈ A := ⟨s, left_cell s⟩

theorem right_mem (s : S) : right s ∈ B := ⟨1, s, right_cell s⟩

theorem sides_mem (s t : S) : sides s t ∈ B := ⟨s, t, sides_cell s t⟩

/-- Row permutation gives the first subgroup as a copy of the symmetric group. -/
def rowHom : S →* A where
  toFun s := ⟨left s, left_mem s⟩
  map_one' := Subtype.ext (ext_cell (fun i j => left_cell 1 i j))
  map_mul' s t := by
    apply Subtype.ext
    apply ext_cell
    intro i j
    change left (s * t) _ = (left s * left t) _
    rw [AddAut.mul_apply, left_cell, left_cell, left_cell]
    rfl

theorem rowHom_bijective : Function.Bijective rowHom := by
  constructor
  · intro s t e
    apply Equiv.Perm.ext
    intro i
    have h : left s (cell i 0) = left t (cell i 0) :=
      congrArg (fun x : A => x.val (cell i 0)) e
    rw [left_cell, left_cell] at h
    exact ((cell_inj _ _ _ _).mp h).1
  · rintro ⟨g, s, hs⟩
    exact ⟨s, Subtype.ext (ext_cell (fun i j => (left_cell s i j).trans (hs i j).symm))⟩

/-- The two axes give a direct product of symmetric groups. -/
def axesHom : S × S →* B where
  toFun p := ⟨sides p.1 p.2, sides_mem _ _⟩
  map_one' := Subtype.ext (ext_cell (fun i j => sides_cell 1 1 i j))
  map_mul' p q := by
    apply Subtype.ext
    apply ext_cell
    intro i j
    change sides (p.1 * q.1) (p.2 * q.2) _ = (sides p.1 p.2 * sides q.1 q.2) _
    rw [AddAut.mul_apply, sides_cell, sides_cell, sides_cell]
    rfl

theorem axesHom_bijective : Function.Bijective axesHom := by
  constructor
  · intro p q e
    have h : ∀ i j, p.1 i = q.1 i ∧ p.2 j = q.2 j := by
      intro i j
      have he : sides p.1 p.2 (cell i j) = sides q.1 q.2 (cell i j) :=
        congrArg (fun x : B => x.val (cell i j)) e
      rw [sides_cell, sides_cell] at he
      exact (cell_inj _ _ _ _).mp he
    exact Prod.ext (Equiv.Perm.ext (fun i => (h i 0).1)) (Equiv.Perm.ext (fun j => (h 0 j).2))
  · rintro ⟨g, s, t, h⟩
    exact ⟨(s, t), Subtype.ext (ext_cell (fun i j => (sides_cell s t i j).trans (h i j).symm))⟩

noncomputable def rowEquiv : S ≃* A := MulEquiv.ofBijective rowHom rowHom_bijective

noncomputable def axesEquiv : (S × S) ≃* B := MulEquiv.ofBijective axesHom axesHom_bijective

theorem card_S : Nat.card S = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem card_A : Nat.card A = 6 :=
  (Nat.card_congr rowEquiv.toEquiv.symm).trans card_S

theorem card_B : Nat.card B = 36 := by
  rw [Nat.card_congr axesEquiv.toEquiv.symm, Nat.card_prod, card_S]

theorem vectorPerm_surjective : Function.Surjective vectorPerm := by
  intro f
  have hv : ∀ i, ∃ j, f (vec i) = vec j := by
    intro i
    rcases (by decide : ∀ x : W, x = 0 ∨ ∃ j, x = vec j) (f (vec i)) with h | h
    · exact False.elim ((by decide : ∀ k, vec k ≠ 0) i ((map_eq_zero_iff f f.injective).mp h))
    · exact h
  choose p hp using hv
  have hinj : Function.Injective p := by
    intro i k e
    apply (by decide : ∀ i k, vec i = vec k → i = k) i k
    apply f.injective
    rw [hp, hp, e]
  let s := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  refine ⟨s, AddEquiv.ext (fun x => ?_)⟩
  rcases (by decide : ∀ x : W, x = 0 ∨ ∃ j, x = vec j) x with rfl | ⟨i, rfl⟩
  · rw [map_zero, map_zero]
  · exact (vectorPerm_vec s i).trans (hp i).symm

def diagonal : AddAut W →* A where
  toFun f := ⟨f.prodCongr f, by
    obtain ⟨s, rfl⟩ := vectorPerm_surjective f
    exact left_mem s⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonal_bijective : Function.Bijective diagonal := by
  constructor
  · intro f g e
    exact AddEquiv.ext (fun x => congrArg (fun h : A => (h.val (x, 0)).1) e)
  · intro g
    obtain ⟨s, rfl⟩ := rowHom_bijective.2 g
    exact ⟨vectorPerm s, rfl⟩

def diagonalEquiv : AddAut W ≃* A := MulEquiv.ofBijective diagonal diagonal_bijective

theorem diagonalEquiv_apply (f : AddAut W) (x : V) :
    (diagonalEquiv f).val x = (f x.1, f x.2) := rfl

theorem transpose_sides (s t : S) :
    transpose * sides s t * transpose = sides t s := by
  apply ext_cell
  intro i j
  rw [AddAut.mul_apply, AddAut.mul_apply, transpose_cell, sides_cell,
    transpose_cell, sides_cell]

theorem transpose_not_B : transpose ∉ B :=
  fun h => transpose_not_normalizer_A (B_le_normalizer_A h)

private theorem separate (a b : B) : a.val ≠ b.val * transpose := by
  intro h
  have ht := B.mul_mem (B.inv_mem b.property) a.property
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul] at ht
  exact transpose_not_B ht

/-- The two cosets are disjoint, and swapping the axes exchanges them. -/
def orientations : (B ⊕ B) → C
  | .inl b => ⟨b.val, B_le_C b.property⟩
  | .inr b => ⟨b.val * transpose, C.mul_mem (B_le_C b.property) transpose_mem⟩

theorem orientations_bijective : Function.Bijective orientations := by
  constructor
  · intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : C => z.val) he))
      | inr b => exact (separate a b (congrArg (fun z : C => z.val) he)).elim
    | inr a =>
      cases y with
      | inl b => exact (separate b a (congrArg (fun z : C => z.val) he.symm)).elim
      | inr b =>
        have e : a.val * transpose = b.val * transpose := congrArg (fun z : C => z.val) he
        exact congrArg Sum.inr (Subtype.ext (mul_right_cancel e))
  · rintro ⟨g, hg⟩
    rcases classify hg with h | h
    · exact ⟨.inl ⟨g, h⟩, rfl⟩
    · refine ⟨.inr ⟨g * transpose, h⟩, Subtype.ext ?_⟩
      change g * transpose * transpose = g
      rw [mul_assoc, transpose_sq, mul_one]

theorem card_C : Nat.card C = 72 := by
  let e := Equiv.ofBijective orientations orientations_bijective
  rw [Nat.card_congr e.symm, Nat.card_sum, card_B]

theorem normalizer_chain :
    A < B ∧ B < C ∧ A.normalizer = B ∧ B.normalizer = C ∧ C.normalizer = C := by
  have h₁ : A ≠ B := by
    intro h
    have e := card_A
    rw [h, card_B] at e
    contradiction
  have h₂ : B ≠ C := by
    intro h
    exact transpose_not_B (h.symm ▸ transpose_mem)
  exact ⟨lt_of_le_of_ne A_le_B h₁, lt_of_le_of_ne B_le_C h₂,
    normalizer_A, normalizer_B, normalizer_C⟩

end

end GridTower.Grid

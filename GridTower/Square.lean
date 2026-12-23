import GridTower.Grid
import GridTower.Affine
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The three affine groups of the binary matrix grid

In each of the three linear groups the elements whose cubes are the identity
form a subgroup. It rotates rows in the first case, and independently rotates
rows and columns in the other two. This gives the odd normal subgroup needed
for the affine automorphism theorem.
-/

namespace GridTower.Square

open GridTower.Grid

abbrev U := Multiplicative V
abbrev lin (H : Subgroup L) := H.comap (MulAutMultiplicative V).toMonoidHom
abbrev F₁ := Affine.GroupOf (lin A)
abbrev F₂ := Affine.GroupOf (lin B)
abbrev F₃ := Affine.GroupOf (lin C)

/-- Change of convention from multiplication of translations to addition. -/
def linEquiv (H : Subgroup L) : lin H ≃* H where
  toFun g := ⟨MulAutMultiplicative V g.val, g.property⟩
  invFun g := ⟨(MulAutMultiplicative V).symm g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem lin_normalizer (H : Subgroup L) : (lin H).normalizer = lin H.normalizer :=
  (H.comap_normalizer_eq_of_surjective (f := (MulAutMultiplicative V).toMonoidHom)
    (MulAutMultiplicative V).surjective).symm

theorem exponent_two (v : U) : v ^ 2 = 1 := by
  rw [sq]
  exact congrArg Multiplicative.ofAdd
    ((by decide : ∀ x : V, x + x = 0) v.toAdd)

private def rot : S := Equiv.swap 0 1 * Equiv.swap 1 2
private def row : L := swapRows 0 1 * swapRows 1 2
private def col : L := transpose * row * transpose

private theorem row_cell (i j : I) : row (cell i j) = cell (rot i) j := by
  rw [row, AddAut.mul_apply, swapRows_cell, swapRows_cell]
  rfl

private theorem col_cell (i j : I) : col (cell i j) = cell i (rot j) := by
  rw [col, AddAut.mul_apply, transpose_cell, AddAut.mul_apply, row_cell, transpose_cell]

private theorem row_mem : row ∈ A :=
  A.mul_mem (swapRows_mem 0 1) (swapRows_mem 1 2)

private theorem col_mem : col ∈ B := transpose_conj (A_le_B row_mem)

private theorem row_fixed : ∀ x : V, row x = x → x = 0 := by decide

private theorem row_cube : row ^ 3 = 1 := by
  apply ext_cell
  intro i j
  have hr : ∀ k, rot (rot (rot k)) = k := by decide
  simp only [pow_succ, pow_zero, one_mul, AddAut.mul_apply, row_cell, hr, AddAut.one_apply]

private theorem col_cube : col ^ 3 = 1 := by
  apply ext_cell
  intro i j
  have hr : ∀ k, rot (rot (rot k)) = k := by decide
  simp only [pow_succ, pow_zero, one_mul, AddAut.mul_apply, col_cell, hr, AddAut.one_apply]

private def liftL {H : Subgroup L} (g : L) (hg : g ∈ H) : lin H :=
  (linEquiv H).symm ⟨g, hg⟩

private theorem fixed {H : Subgroup L} (ha : A ≤ H) : Affine.TrivialFixed (lin H) := by
  intro v hv
  exact congrArg Multiplicative.ofAdd (row_fixed v.toAdd (hv (liftL row (ha row_mem))))

theorem trivialFixed₁ : Affine.TrivialFixed (lin A) := fixed le_rfl
theorem trivialFixed₂ : Affine.TrivialFixed (lin B) := fixed A_le_B
theorem trivialFixed₃ : Affine.TrivialFixed (lin C) := fixed (A_le_B.trans B_le_C)

section Rotations

/-- A grid symmetry whose cube is the identity cannot interchange rows
and columns. -/
private theorem cube_mem_B {g : L} (hg : g ∈ C) (hg3 : g ^ 3 = 1) : g ∈ B := by
  rcases classify hg with hb | hb
  · exact hb
  have hg2 : g ^ 2 ∈ B := by
    have e := B.mul_mem hb (transpose_conj hb)
    simpa only [mul_assoc, transpose_sq, mul_one, sq] using e
  have e : (g ^ 2)⁻¹ = g := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ]
    exact hg3
  exact e ▸ B.inv_mem hg2

private theorem cube_sides {g : L} {s t : S} (hg3 : g ^ 3 = 1)
    (h : ∀ i j, g (cell i j) = cell (s i) (t j)) :
    (∀ i, s (s (s i)) = i) ∧ (∀ j, t (t (t j)) = j) := by
  have he (i j : I) := congrArg (fun a : L => a (cell i j)) hg3
  simp only [pow_succ, pow_zero, one_mul, AddAut.mul_apply, h, AddAut.one_apply, cell_inj] at he
  exact ⟨fun i => (he i 0).1, fun j => (he 0 j).2⟩

private theorem commute_rots :
    ∀ s t : S, (∀ i, s (s (s i)) = i) → (∀ i, t (t (t i)) = i) →
      ∀ i, s (t i) = t (s i) := by decide

private theorem cube_commute {g h : L} (hg : g ∈ C) (hh : h ∈ C)
    (hg3 : g ^ 3 = 1) (hh3 : h ^ 3 = 1) : Commute g h := by
  obtain ⟨s, t, hs⟩ := cube_mem_B hg hg3
  obtain ⟨u, v, hu⟩ := cube_mem_B hh hh3
  obtain ⟨hs3, ht3⟩ := cube_sides hg3 hs
  obtain ⟨hu3, hv3⟩ := cube_sides hh3 hu
  apply ext_cell
  intro i j
  rw [AddAut.mul_apply, AddAut.mul_apply, hs, hu, hs, hu,
    commute_rots s u hs3 hu3, commute_rots t v ht3 hv3]

private def view (H : Subgroup L) : lin H →* L :=
  H.subtype.comp (linEquiv H).toMonoidHom

private theorem view_injective (H : Subgroup L) : Function.Injective (view H) :=
  Subtype.val_injective.comp (linEquiv H).injective

private theorem view_mem {H : Subgroup L} (g : lin H) : view H g ∈ H :=
  (linEquiv H g).property

private theorem view_cube {H : Subgroup L} {g : lin H} :
    view H g ^ 3 = 1 ↔ g ^ 3 = 1 := by
  rw [← map_pow, map_eq_one_iff _ (view_injective H)]

variable {H : Subgroup L} (hC : H ≤ C)

/-- The subgroup rotating the two directions of the grid. -/
private def rotations (hC : H ≤ C) : Subgroup (lin H) where
  carrier := {g | g ^ 3 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro g h hg hh
    change (g * h) ^ 3 = 1
    have hc : Commute g h := by
      change g * h = h * g
      apply view_injective H
      rw [map_mul, map_mul]
      exact cube_commute (hC (view_mem g)) (hC (view_mem h))
        (view_cube.mpr hg) (view_cube.mpr hh)
    rw [hc.mul_pow, show g ^ 3 = 1 from hg, show h ^ 3 = 1 from hh, one_mul]
  inv_mem' := by
    intro g hg
    change g⁻¹ ^ 3 = 1
    rw [inv_pow, show g ^ 3 = 1 from hg, inv_one]

private instance rotations_normal : (rotations hC).Normal := by
  constructor
  intro g hg a
  change (a * g * a⁻¹) ^ 3 = 1
  change (MulAut.conj a g) ^ 3 = 1
  rw [← map_pow, show g ^ 3 = 1 from hg, map_one]

private theorem rotations_odd : Odd (Nat.card (rotations hC)) := by
  apply Nat.not_even_iff_odd.mp
  intro heven
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 heven.two_dvd
  have hx3 : x ^ 3 = 1 := Subtype.ext x.property
  have hdvd := orderOf_dvd_of_pow_eq_one hx3
  rw [hx] at hdvd
  exact (by decide : ¬2 ∣ 3) hdvd

private theorem rotations_fixed (ha : A ≤ H) :
    ∀ v : U, (∀ q : rotations hC, (lin H).subtype q.val v = v) → v = 1 := by
  intro v hv
  have hr : liftL row (ha row_mem) ∈ rotations hC :=
    view_cube.mp row_cube
  exact congrArg Multiplicative.ofAdd (row_fixed v.toAdd (hv ⟨_, hr⟩))

private theorem central_rot :
    ∀ s : S, (∀ i, rot (s i) = s (rot i)) → ∀ i, s (s (s i)) = i := by decide

private theorem comm_row_mem_B {g : L} (hg : g ∈ C) (hrow : row * g = g * row) :
    g ∈ B := by
  rcases classify hg with hb | ⟨s, t, hs⟩
  · exact hb
  have act (i j : I) : g (cell i j) = cell (s j) (t i) := by
    simpa only [AddAut.mul_apply, transpose_cell] using hs j i
  have h := congrArg (fun a : L => a (cell 0 0)) hrow
  simp only [AddAut.mul_apply, row_cell, act, cell_inj] at h
  exact False.elim ((by decide : ∀ i, rot i ≠ i) (s 0) h.1)

private theorem comm_rows_cube {g : L} {s t : S}
    (hs : ∀ i j, g (cell i j) = cell (s i) (t j))
    (hrow : row * g = g * row) (hcol : t = 1 ∨ col * g = g * col) : g ^ 3 = 1 := by
  have hs3 : ∀ i, s (s (s i)) = i := by
    apply central_rot
    intro i
    have h := congrArg (fun a : L => a (cell i 0)) hrow
    simp only [AddAut.mul_apply, hs, row_cell, cell_inj] at h
    exact h.1
  have ht3 : ∀ i, t (t (t i)) = i := by
    rcases hcol with ht | hcol
    · rw [ht]
      exact fun _ => rfl
    apply central_rot
    intro j
    have h := congrArg (fun a : L => a (cell 0 j)) hcol
    simp only [AddAut.mul_apply, hs, col_cell, cell_inj] at h
    exact h.2
  apply ext_cell
  intro i j
  simp only [pow_succ, pow_zero, one_mul, AddAut.mul_apply, hs, hs3, ht3, AddAut.one_apply]

private theorem rotations_centralizer (ha : A ≤ H) (hcase : H = A ∨ B ≤ H) :
    Subgroup.centralizer (rotations hC : Set (lin H)) ≤ rotations hC := by
  intro g hg
  have hcomm (a : L) (ha : a ∈ H) (hcube : a ^ 3 = 1) :
      a * view H g = view H g * a := by
    have hr : liftL a ha ∈ rotations hC := view_cube.mp hcube
    have he := congrArg (view H) (Subgroup.mem_centralizer_iff.mp hg _ hr)
    rw [map_mul, map_mul] at he
    exact he
  have hr := hcomm row (ha row_mem) row_cube
  apply view_cube.mp
  rcases hcase with he | hb
  · have hm : view H g ∈ A := (le_of_eq he) (view_mem g)
    obtain ⟨s, hs⟩ := hm
    exact comm_rows_cube (s := s) (t := 1) hs hr (.inl rfl)
  · obtain ⟨s, t, hs⟩ := comm_row_mem_B (hC (view_mem g)) hr
    exact comm_rows_cube hs hr (.inr (hcomm col (hb col_mem) col_cube))

end Rotations

private theorem criteria {H : Subgroup L} (ha : A ≤ H) (hC : H ≤ C)
    (hcase : H = A ∨ B ≤ H) :
    Affine.TranslationsCharacteristic (lin H) ∧ Affine.Principal (lin H) :=
  ⟨Affine.translations_characteristic (rotations hC) (rotations_odd hC)
      (rotations_centralizer hC ha hcase) exponent_two,
    Affine.principal_of_odd_normal (rotations hC) (rotations_fixed hC ha)
      (rotations_odd hC) exponent_two⟩

private theorem criteria₁ :
    Affine.TranslationsCharacteristic (lin A) ∧ Affine.Principal (lin A) :=
  criteria le_rfl (A_le_B.trans B_le_C) (.inl rfl)

private theorem criteria₂ :
    Affine.TranslationsCharacteristic (lin B) ∧ Affine.Principal (lin B) :=
  criteria A_le_B B_le_C (.inr le_rfl)

private theorem criteria₃ :
    Affine.TranslationsCharacteristic (lin C) ∧ Affine.Principal (lin C) :=
  criteria (A_le_B.trans B_le_C) le_rfl (.inr B_le_C)

theorem characteristic₁ : Affine.TranslationsCharacteristic (lin A) := criteria₁.1
theorem characteristic₂ : Affine.TranslationsCharacteristic (lin B) := criteria₂.1
theorem characteristic₃ : Affine.TranslationsCharacteristic (lin C) := criteria₃.1

theorem principal₁ : Affine.Principal (lin A) := criteria₁.2
theorem principal₂ : Affine.Principal (lin B) := criteria₂.2
theorem principal₃ : Affine.Principal (lin C) := criteria₃.2

private noncomputable def successor {H J : Subgroup L}
    (hfix : Affine.TrivialFixed (lin H))
    (h : Affine.TranslationsCharacteristic (lin H) ∧ Affine.Principal (lin H))
    (he : H.normalizer = J) :
    Affine.GroupOf (lin J) ≃* MulAut (Affine.GroupOf (lin H)) := by
  have hn : (lin H).normalizer = lin J := (lin_normalizer H).trans (congrArg lin he)
  rw [← hn]
  exact Affine.normalizerEquiv hfix h.2 h.1

/-- The extra automorphisms of the first affine group are independent
permutations of the columns. -/
noncomputable def aut_F₁ : F₂ ≃* MulAut F₁ :=
  successor trivialFixed₁ criteria₁ normalizer_A

/-- The next step adjoins transpose. -/
noncomputable def aut_F₂ : F₃ ≃* MulAut F₂ :=
  successor trivialFixed₂ criteria₂ normalizer_B

/-- The last group is fixed under the automorphism operation. -/
noncomputable def aut_F₃ : F₃ ≃* MulAut F₃ :=
  successor trivialFixed₃ criteria₃ normalizer_C

/-- The fixed point is complete. -/
theorem complete_F₃ : Function.Bijective (MulAut.conj : F₃ → MulAut F₃) :=
  (Affine.complete_iff trivialFixed₃ principal₃ characteristic₃).mpr
    ((lin_normalizer C).trans (congrArg lin normalizer_C))

private theorem card_affine (H : Subgroup L) :
    Nat.card (Affine.GroupOf (lin H)) = 16 * Nat.card H := by
  rw [SemidirectProduct.card, Nat.card_congr (linEquiv H).toEquiv]
  have h : Nat.card (Multiplicative V) = 16 := by
    change Nat.card V = 16
    rw [Nat.card_eq_fintype_card]
    simp only [V, W, Fintype.card_prod, Fintype.card_fin]
  rw [h]

theorem card_F₁ : Nat.card F₁ = 96 := by rw [card_affine A, card_A]
theorem card_F₂ : Nat.card F₂ = 576 := by rw [card_affine B, card_B]
theorem card_F₃ : Nat.card F₃ = 1152 := by rw [card_affine C, card_C]

end GridTower.Square

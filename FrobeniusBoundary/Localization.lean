import Mathlib.Algebra.Exact

/-!
# Compact cohomology and one surviving stratum

A finite closed filtration gives an exact sequence in every degree at
each step. The new stratum is open in the new closed union. We use its
extension map and restriction to the previous closed union. No splitting
of a filtration or of a long exact sequence is part of the input.
-/

namespace FrobeniusBoundary.Localization

open Function

universe u v

/-- Cohomology groups and localization maps. A finite filtration can be
extended by repeating its last union and taking the remaining layers empty.
All results at stage n only use steps strictly below n. -/
structure Filtration where
  total : ℕ → ℤ → Type u
  layer : ℕ → ℤ → Type v
  [totalGroup (k : ℕ) (i : ℤ) : AddCommGroup (total k i)]
  [layerGroup (k : ℕ) (i : ℤ) : AddCommGroup (layer k i)]
  extend : ∀ k i, layer k i →+ total (k + 1) i
  restrict : ∀ k i, total (k + 1) i →+ total k i
  connect : ∀ k i, total k i →+ layer k (i + 1)
  exactTotal : ∀ k i, Exact (extend k i) (restrict k i)
  exactClosed : ∀ k i, Exact (restrict k i) (connect k i)
  exactOpen : ∀ k i, Exact (connect k i) (extend k (i + 1))

attribute [instance] Filtration.totalGroup Filtration.layerGroup

private theorem inj_of_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (h : Exact f g) (ha : Subsingleton A) : Injective g := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨a, rfl⟩ := (h b).mp hb
  rw [ha.elim a 0, map_zero]

private theorem surj_of_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (h : Exact f g) (hc : Subsingleton C) : Surjective f :=
  fun b => (h b).mp (hc.elim _ _)

namespace Filtration

variable (F : Filtration) {k n s : ℕ} {i : ℤ}

/-- Adjoining a stratum with zero cohomology in degrees i and i+1
leaves cohomology in degree i unchanged. -/
theorem restrict_bijective (hi : Subsingleton (F.layer k i))
    (hs : Subsingleton (F.layer k (i + 1))) : Bijective (F.restrict k i) :=
  ⟨inj_of_exact (F.exactTotal k i) hi, surj_of_exact (F.exactClosed k i) hs⟩

/-- Vanishing on the preceding union in degrees i-1 and i identifies
the open stratum with the next union in degree i. -/
theorem extend_bijective (hp : Subsingleton (F.total k (i - 1)))
    (hi : Subsingleton (F.total k i)) : Bijective (F.extend k i) := by
  refine ⟨?_, surj_of_exact (F.exactTotal k i) hi⟩
  have hx : ∀ j, Subsingleton (F.total k j) → Injective (F.extend k (j + 1)) :=
    fun j hj => inj_of_exact (F.exactOpen k j) hj
  have he : i = (i - 1 + 1) := (sub_add_cancel _ _).symm
  rw [he]
  exact hx _ hp

/-- The extension of a succession of acyclic layers is acyclic.
For vanishing alone the single degree i suffices. -/
theorem vanishing (h0 : Subsingleton (F.total 0 i))
    (h : ∀ k < n, Subsingleton (F.layer k i)) : Subsingleton (F.total n i) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have : Subsingleton (F.total n i) := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    exact (inj_of_exact (F.exactTotal n i) (h n (Nat.lt_succ_self _))).subsingleton

/-- Composite restriction through consecutive closed unions. -/
def cut (h : s ≤ n) (i : ℤ) : F.total n i →+ F.total s i :=
  Nat.leRecOn (C := fun m => F.total m i →+ F.total s i)
    h (fun {k} r => r.comp (F.restrict k i)) (AddMonoidHom.id _)

theorem cut_self (x : F.total n i) : F.cut (le_refl n) i x = x := by
  unfold cut
  rw [Nat.leRecOn_self]
  rfl

theorem cut_succ (h : s ≤ n) (x : F.total (n + 1) i) :
    F.cut (Nat.le_succ_of_le h) i x = F.cut h i (F.restrict n i x) := by
  unfold cut
  rw [Nat.leRecOn_succ h]
  rfl

theorem cut_bijective (h : s ≤ n)
    (hz : ∀ k, s ≤ k → k < n →
      Subsingleton (F.layer k i) ∧ Subsingleton (F.layer k (i + 1))) :
    Bijective (F.cut h i) := by
  induction n, h using Nat.le_induction with
  | base =>
    have he : ⇑(F.cut (le_refl s) i) = id := funext (fun x => F.cut_self x)
    rw [he]
    exact bijective_id
  | succ n h ih =>
    have he : ⇑(F.cut (Nat.le_succ_of_le h) i) =
        F.cut h i ∘ F.restrict n i := funext (F.cut_succ h)
    rw [he]
    obtain ⟨h₁, h₂⟩ := hz n h (Nat.lt_succ_self _)
    exact (ih (fun k hk hn => hz k hk (Nat.lt_succ_of_lt hn))).comp
      (F.restrict_bijective h₁ h₂)

/-- Degree-local vanishing conditions around a distinguished stratum s.
There is no vanishing hypothesis on that stratum itself. -/
structure Window (n s : ℕ) (i : ℤ) : Prop where
  index : s < n
  empty : Subsingleton (F.total 0 (i - 1)) ∧ Subsingleton (F.total 0 i)
  earlier : ∀ k < s, Subsingleton (F.layer k (i - 1)) ∧ Subsingleton (F.layer k i)
  later : ∀ k, s < k → k < n →
    Subsingleton (F.layer k i) ∧ Subsingleton (F.layer k (i + 1))

theorem window_of_acyclic (hs : s < n) (h0 : ∀ j, Subsingleton (F.total 0 j))
    (h : ∀ k < n, k ≠ s → ∀ j, Subsingleton (F.layer k j)) (i : ℤ) :
    F.Window n s i where
  index := hs
  empty := ⟨h0 _, h0 _⟩
  earlier k hk := ⟨h k (hk.trans hs) hk.ne _, h k (hk.trans hs) hk.ne _⟩
  later k hk hn := ⟨h k hn hk.ne' _, h k hn hk.ne' _⟩

variable {F}

theorem Window.extend_bijective (h : F.Window n s i) : Bijective (F.extend s i) :=
  F.extend_bijective
    (F.vanishing h.empty.1 fun k hk => (h.earlier k hk).1)
    (F.vanishing h.empty.2 fun k hk => (h.earlier k hk).2)

/-- The canonical identification is restriction to stage s+1 followed
by the inverse of extension from the open stratum s. -/
noncomputable def survivor (h : F.Window n s i) : F.total n i ≃+ F.layer s i :=
  (AddEquiv.ofBijective (F.cut h.index i) (F.cut_bijective h.index h.later)).trans
    (AddEquiv.ofBijective (F.extend s i) h.extend_bijective).symm

theorem extend_survivor (h : F.Window n s i) (x : F.total n i) :
    F.extend s i (survivor h x) = F.cut h.index i x :=
  (AddEquiv.ofBijective (F.extend s i) h.extend_bijective).apply_symm_apply _

/-- Compact cohomology in every degree, for a filtration with empty initial
union and all strata except the distinguished one acyclic. -/
noncomputable def single_layer (hs : s < n) (h0 : ∀ j, Subsingleton (F.total 0 j))
    (h : ∀ k < n, k ≠ s → ∀ j, Subsingleton (F.layer k j)) (i : ℤ) :
    F.total n i ≃+ F.layer s i :=
  survivor (F.window_of_acyclic hs h0 h i)

theorem survivor_eq_iff (h : F.Window n s i) (x : F.total n i) (y : F.layer s i) :
    survivor h x = y ↔ F.cut h.index i x = F.extend s i y := by
  rw [← extend_survivor h]
  exact h.extend_bijective.1.eq_iff.symm

/-- Adjoining any number of further acyclic layers preserves the comparison. -/
theorem cut_trans {m : ℕ} (h : s ≤ m) (g : m ≤ n) (x : F.total n i) :
    F.cut (h.trans g) i x = F.cut h i (F.cut g i x) := by
  induction n, g using Nat.le_induction with
  | base => rw [cut_self]
  | succ n g ih =>
    rw [F.cut_succ (h.trans g), F.cut_succ g]
    exact ih _

theorem survivor_cut {m : ℕ} (h : F.Window n s i) (g : F.Window m s i)
    (hm : m ≤ n) (x : F.total n i) :
    survivor h x = survivor g (F.cut hm i x) := by
  rw [survivor_eq_iff, extend_survivor]
  exact cut_trans g.index hm x

/-- Naturality needs commutation only with restrictions above the
surviving layer and with its extension, in the two degrees compared. -/
theorem survivor_natural {G : Filtration} {j : ℤ}
    (h : F.Window n s i) (g : G.Window n s j)
    (a : ∀ k, F.total k i →+ G.total k j)
    (b : F.layer s i →+ G.layer s j)
    (hr : ∀ k, s < k → k < n → ∀ x, G.restrict k j (a (k + 1) x) = a k (F.restrict k i x))
    (he : ∀ x, G.extend s j (b x) = a (s + 1) (F.extend s i x)) (x : F.total n i) :
    survivor g (a n x) = b (survivor h x) := by
  rw [survivor_eq_iff, he, extend_survivor]
  suffices hc : ∀ m, ∀ hm : s + 1 ≤ m, m ≤ n → ∀ y : F.total m i,
      G.cut hm j (a m y) = a (s + 1) (F.cut hm i y) from hc n h.index le_rfl x
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ y
    rw [cut_self, cut_self]
  | succ m hm ih =>
    intro hn y
    rw [G.cut_succ hm, F.cut_succ hm, hr m hm hn]
    exact ih (Nat.le_of_succ_le hn) _

/-- If the layer in degree j+d computes H in degree j, the comparison
with the filtered total removes the same shift. -/
noncomputable def unshift {H : ℤ → Type*} [∀ j, AddCommGroup (H j)]
    (d : ℤ) (window : ∀ j, F.Window n s j)
    (layerIso : ∀ j, F.layer s (j + d) ≃+ H j) (j : ℤ) :
    F.total n (j + d) ≃+ H j :=
  (survivor (window _)).trans (layerIso j)

/-- In particular, concentration of the total at degree c gives
concentration of the second factor at c-d. -/
theorem concentration {H : ℤ → Type*} [∀ j, AddCommGroup (H j)]
    (c d : ℤ) (window : ∀ j, F.Window n s j)
    (layerIso : ∀ j, F.layer s (j + d) ≃+ H j)
    (vanish : ∀ j, j ≠ c → Subsingleton (F.total n j))
    (j : ℤ) (hj : j ≠ c - d) : Subsingleton (H j) := by
  have hc : j + d ≠ c := fun he => hj (eq_sub_iff_add_eq.mpr he)
  have := vanish (j + d) hc
  exact (unshift d window layerIso j).surjective.subsingleton

end Filtration

end FrobeniusBoundary.Localization

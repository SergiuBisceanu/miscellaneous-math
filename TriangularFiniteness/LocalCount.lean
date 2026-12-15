import TriangularFiniteness.Local
import TriangularFiniteness.Average
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

/-!
## Summing the local fibres (§4)

We count the actual triples according to their matrix product F and the
truncated valuation of their product of differences. The support at a
positive valuation is the set of units which occur, so the precision of
the lower left entry bounds its cardinality. The exact partition feeds
the real inequality in Average.aggregate.
-/

open Finset
open scoped Classical
noncomputable section
namespace TriangularFiniteness.Local.Depth
open Triple

variable {R : Type*} [CommRing R]

private def level (V : Depth R) (h : ℕ) (w : Triple R) :=
  min (V.v w.P) (V.e - h)

section
variable (V : Depth R) (h : ℕ) {U : Finset R} (A : U → Mat R) (S : U → Finset (Triple R))

private def slice (u : U) (B : Mat R) (τ : ℕ) : Finset (Triple R) :=
  (S u).filter fun w => (F (A u) w, level V h w) = (B, τ)

private def total (B : Mat R) (τ : ℕ) : ℝ :=
  ∑ u, ((slice V h A S u B τ).card : ℝ)

private def active (B : Mat R) (τ : ℕ) : Finset U :=
  univ.filter fun u => (slice V h A S u B τ).Nonempty

private theorem mem_slice {u : U} {B : Mat R} {τ : ℕ} {w : Triple R} :
    w ∈ slice V h A S u B τ ↔ w ∈ S u ∧ F (A u) w = B ∧ level V h w = τ := by
  simp [slice]

/-- Every retained triple belongs to one matrix and one valuation. -/
private theorem partition (C : Finset (Mat R)) (l : ℕ)
    (hF : ∀ u, ∀ w ∈ S u, F (A u) w ∈ C)
    (good : ∀ u, ∀ w ∈ S u, V.v w.r ≤ l ∧ V.v w.s ≤ l ∧
        V.v (w.r + w.s) ≤ l ∧ V.v (D (A u) w) ≤ l) :
    (∑ u, ((S u).card : ℝ)) = ∑ B : C, (total V h A S B 0 +
      ∑ i ∈ range (2*l), total V h A S B (i+1)) := by
  have split (u : U) : ((S u).card : ℝ) =
      ∑ B ∈ C, ∑ τ ∈ range (2*l+1), ((slice V h A S u B τ).card : ℝ) := by
    have hm : ∀ w ∈ S u, (F (A u) w, level V h w) ∈ C ×ˢ range (2*l+1) := by
      intro w hw
      refine mem_product.mpr ⟨hF u w hw, mem_range.mpr ?_⟩
      obtain ⟨hr, hs, _⟩ := good u w hw
      change level V h w < 2*l+1
      rw [level, P, V.mul]
      omega
    have hh := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))
    rw [sum_product] at hh
    simpa only [sum_const, nsmul_eq_mul, mul_one, slice] using hh.symm
  calc
    _ = ∑ B ∈ C, ∑ τ ∈ range (2*l+1), total V h A S B τ := by
      simp only [split, total]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [← sum_coe_sort C]
      exact sum_congr rfl fun B _ => (sum_range_succ' _ _).trans (add_comm _ _)

/-- The nonempty unit fibres contribute at most the common bound in
Depth.strata each. -/
private theorem total_bound (l : ℕ) (B : Mat R) (τ : ℕ)
    (hu : ∀ u, V.v (A u).c = h) (hd : ∀ u, V.v (A u).det = 0)
    (good : ∀ u, ∀ w ∈ S u, V.v w.r ≤ l ∧ V.v w.s ≤ l ∧
        V.v (w.r + w.s) ≤ l ∧ V.v (D (A u) w) ≤ l) :
    total V h A S B τ ≤ ((active V h A S B τ).card : ℝ) *
      (2 * (V.q : ℝ) ^ (7*h+τ+l+(if τ = 0 then l else 0))) := by
  let N := 2 * V.q ^ (7*h+τ+l+(if τ = 0 then l else 0))
  have hs (u : U) : (slice V h A S u B τ).card ≤ N := by
    have mem := fun {w} (hw : w ∈ slice V h A S u B τ) =>
      (mem_slice V h A S).mp hw
    exact (V.strata (A u) (slice V h A S u B τ) h l τ (hu u) (hd u)
      (fun _ hw _ ht => (mem hw).2.1.trans (mem ht).2.1.symm)
      (fun _ hw => (mem hw).2.2)
      (fun w hw => good u w (mem hw).1)).2
  calc
    _ = ∑ u ∈ active V h A S B τ, ((slice V h A S u B τ).card : ℝ) := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ hn
      have hh : ¬ (slice V h A S u B τ).Nonempty :=
        fun hw => hn (mem_filter.mpr ⟨mem_univ _, hw⟩)
      simp [not_nonempty_iff_eq_empty.mp hh]
    _ ≤ ∑ _u ∈ active V h A S B τ, (N : ℝ) :=
      sum_le_sum fun u _ => by exact_mod_cast hs u
    _ = _ := by simp [N, sum_const, nsmul_eq_mul]

/-- At fixed matrix and stratum, every active unit satisfies a congruence
in its square. This also treats empty strata above the ring depth. -/
private theorem active_bound (B : Mat R) (τ : ℕ) {c d : R}
    (hU : V.q ^ V.e ≤ 2 * U.card)
    (hc : V.v c = h) (hd : V.v d = 0)
    (hA : ∀ u : U, (A u).c = c * (u : R) ^ 2)
    (hv : ∀ u, V.v (A u).c = h) (hdet : ∀ u : U, (A u).det = d) :
    ((active V h A S B τ).card : ℝ) * (Real.sqrt V.q) ^ τ ≤ 4 * (U.card : ℝ) := by
  rcases (active V h A S B τ).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hw (u : U) (hu : u ∈ active V h A S B τ) :
      τ ≤ V.e - h ∧ V.v c + τ ≤ V.v (B.c - c * (u : R)^2 * d) := by
    obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
    obtain ⟨_, he, hl⟩ := (mem_slice V h A S).mp hw
    unfold level at hl
    have hle : h ≤ V.e := hc ▸ V.le c
    have hs := V.unit_precision (A u) w c u τ (hA u) (by omega)
      (by rw [hv]; omega)
    rw [he, hdet, hv] at hs
    rw [hc]
    exact ⟨by omega, hs⟩
  have he : τ ≤ V.e := by
    obtain ⟨u, hu⟩ := hne
    exact (hw u hu).1.trans (Nat.sub_le _ _)
  have hc' := V.unit_count ((active V h A S B τ).image Subtype.val) c d B.c τ hd
    (by
      intro r hr
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
      exact (hw u hu).2)
  rw [card_image_of_injective _ Subtype.val_injective] at hc'
  exact Average.unit_saving (by exact_mod_cast V.hq) he
    (by exact_mod_cast hU) (by exact_mod_cast hc')

end

/-- Local averaging bound for an actual set of retained triples at each
unit. The parameter u is the inverse diagonal unit. The matrix F uses
the adjugate in the middle, so the common determinant d merely scales
the entire target coset C. -/
theorem local_count (V : Depth R) (U : Finset R) (A : U → Mat R)
    (S : U → Finset (Triple R)) (C : Finset (Mat R)) (t : U → ℝ)
    {c d : R} {h l : ℕ} {η δ m : ℝ}
    (hU : V.q ^ V.e ≤ 2 * U.card) (hu : ∀ u : U, V.v u = 0)
    (hc : V.v c = h) (hd : V.v d = 0)
    (hA : ∀ u : U, (A u).c = c * (u : R) ^ 2)
    (hdet : ∀ u : U, (A u).det = d)
    (heta : 0 < η) (hδ : δ = 3 * η) (hm : 0 ≤ m)
    (hle : l + 1 ≤ V.e) (hk : η * (V.q : ℝ) ^ l < 6)
    (hk' : 6 ≤ η * (V.q : ℝ) ^ (l + 1))
    (ht : ∀ u, 0 ≤ t u)
    (hav : (U.card : ℝ) * (η * (V.q : ℝ) ^ V.e) ≤ ∑ u, t u)
    (lower : ∀ u, Average.retained ((V.q : ℝ) ^ (V.e - (l+1))) (t u) ≤ ((S u).card : ℝ))
    (good : ∀ u, ∀ w ∈ S u, V.v w.r ≤ l ∧ V.v w.s ≤ l ∧
        V.v (w.r + w.s) ≤ l ∧ V.v (D (A u) w) ≤ l)
    (hF : ∀ u, ∀ w ∈ S u, F (A u) w ∈ C)
    (coset : m * C.card ≤ (V.q : ℝ) ^ (3 * V.e)) :
    m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * h) := by
  have hq : 2 ≤ (V.q : ℝ) := by exact_mod_cast V.hq
  have hcard : 0 < U.card := by
    have hq' := V.hq
    have : 0 < V.q ^ V.e := pow_pos (by omega) _
    omega
  letI : Nonempty U := (card_pos.mp hcard).to_subtype
  have hv (u : U) : V.v (A u).c = h := by
    have := V.le c
    rw [hA, pow_two, V.mul, V.mul, hu, hc]
    omega
  have hvd (u : U) : V.v (A u).det = 0 := by rw [hdet, hd]
  refine Average.aggregate (I := U) (J := C) (h := h) hq heta hδ hm hle hk hk'
    t (fun u => (S u).card) (fun B => total V h A S B 0)
    (fun B i => (active V h A S B (i+1)).card)
    (fun B i => total V h A S B (i+1))
    ht (by simpa only [Fintype.card_coe] using hav) lower ?_ ?_ ?_
    (partition V h A S C l hF good).le (by simpa only [Fintype.card_coe] using coset)
  · intro B
    have h0 := total_bound V h A S l B 0 hv hvd good
    have hle' : ((active V h A S B 0).card : ℝ) ≤ Fintype.card U := by
      exact_mod_cast card_le_univ (active V h A S B 0)
    have hh := h0.trans (mul_le_mul_of_nonneg_right hle' (by positivity))
    rw [show 7*h+0+l+(if (0:ℕ) = 0 then l else 0) = 7*h+2*l by simp; omega] at hh
    exact hh.trans_eq (by ring)
  · intro B i _
    rw [Fintype.card_coe]
    exact active_bound V h A S B (i+1) hU hc hd hA hv hdet
  · intro B i _
    simpa only [Nat.succ_ne_zero, if_false, Nat.add_zero] using
      total_bound V h A S l B (i+1) hv hvd good

/-- The last valuation ball contains only zero. -/
theorem end_depth (V : Depth R) (x : R) (hx : V.e ≤ V.v x) : x = 0 := by
  by_contra hn
  have hh := V.ball 0 V.e {x, 0} (by
    intro w hw
    rcases (show w = x ∨ w = 0 by simpa using hw) with rfl | rfl
    · simpa using hx
    · simp [V.zero])
  rw [card_pair hn, Nat.sub_self, pow_zero] at hh
  omega

/-- Identify the actual units using only the axioms of Depth and finiteness. -/
theorem isUnit_iff_zero [Finite R] [Nontrivial R] (V : Depth R) (x : R) :
    IsUnit x ↔ V.v x = 0 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hne : ¬ V.e ≤ V.v 1 := fun hh => one_ne_zero (V.end_depth 1 hh)
    have h1 := V.mul 1 1
    rw [one_mul] at h1
    have hh := V.mul x y
    rw [hy] at hh
    omega
  · intro hx
    have hi : Function.Injective (fun y => x * y) := by
      intro y z h
      have hh := V.close (a := y) (b := z) (d := x)
        (by rw [mul_sub]; exact sub_eq_zero.mpr h) hx.le
      rw [Nat.sub_zero] at hh
      exact sub_eq_zero.mp (V.end_depth _ hh)
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hi 1
    exact isUnit_of_mul_eq_one _ _ hy

/-- At least half the elements are units, even at residue size two. -/
theorem units_card [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e) (U : Finset R)
    (hu : ∀ x, x ∈ U ↔ IsUnit x) : V.q ^ V.e ≤ 2 * U.card := by
  have hb := V.ball 0 1 (univ \ U) (by
    intro x hx
    have hh := (mem_sdiff.mp hx).2
    rw [hu, V.isUnit_iff_zero] at hh
    rw [sub_zero]
    omega)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, size] at hb
  have he : V.e ≠ 0 := by
    intro he
    exact one_ne_zero (V.end_depth 1 (by omega))
  have hs : 2 * V.q ^ (V.e - 1) ≤ V.q ^ V.e := by
    have := Nat.mul_le_mul_right (V.q ^ (V.e - 1)) V.hq
    rwa [← pow_succ', Nat.sub_add_cancel (by omega)] at this
  omega

/-- All depths, using actual ring units. The cutoff is chosen internally.
The final hypothesis supplies the retained triples at an allowed cutoff.
The separate exclusion argument constructs these from successful sets. -/
theorem local_count_units [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e) (U : Finset R) (hu : ∀ x, x ∈ U ↔ IsUnit x)
    (A : U → Mat R) (C : Finset (Mat R)) (t : U → ℝ)
    {c d : R} {δ m : ℝ}
    (hd : IsUnit d) (hA : ∀ u : U, (A u).c = c * (u : R) ^ 2)
    (hdet : ∀ u : U, (A u).det = d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 0 ≤ m)
    (ht : ∀ u, 0 ≤ t u)
    (hav : (U.card : ℝ) * (δ / 3 * (V.q : ℝ) ^ V.e) ≤ ∑ u, t u)
    (hne : C.Nonempty) (coset : m * C.card ≤ (V.q : ℝ) ^ (3 * V.e))
    (keep : ∀ l : ℕ, l + 1 ≤ V.e → ∃ S : U → Finset (Triple R),
      (∀ u, Average.retained ((V.q : ℝ) ^ (V.e - (l+1))) (t u) ≤ ((S u).card : ℝ)) ∧
      (∀ u, ∀ w ∈ S u, V.v w.r ≤ l ∧ V.v w.s ≤ l ∧
        V.v (w.r + w.s) ≤ l ∧ V.v (D (A u) w) ≤ l) ∧
      (∀ u, ∀ w ∈ S u, F (A u) w ∈ C)) :
    m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * V.v c) := by
  rcases lt_or_ge (δ / 3 * (V.q : ℝ) ^ V.e) 6 with hsmall | hlarge
  · have hh : 1 ≤ (C.card : ℝ) := by exact_mod_cast card_pos.mpr hne
    exact Average.trivial_range (by exact_mod_cast V.hq) hδ hδ'
      ((le_mul_of_one_le_right hm hh).trans coset) (.inr hsmall)
  have ex : ∃ n : ℕ, 6 ≤ δ / 3 * (V.q : ℝ) ^ n := ⟨_, hlarge⟩
  have hn := Nat.find_spec ex
  have hle := Nat.find_min' ex hlarge
  obtain ⟨l, hl⟩ : ∃ l, Nat.find ex = l + 1 := by
    have hpos : Nat.find ex ≠ 0 := by
      intro hzero
      rw [hzero, pow_zero] at hn
      linarith
    exact ⟨Nat.find ex - 1, by omega⟩
  rw [hl] at hn hle
  have hk := lt_of_not_ge (Nat.find_min ex (show l < Nat.find ex by omega))
  obtain ⟨S, lower, good, hF⟩ := keep l hle
  exact V.local_count U A S C t (V.units_card size U hu)
    (fun u => (V.isUnit_iff_zero _).mp ((hu _).mp u.property)) rfl
    ((V.isUnit_iff_zero _).mp hd) hA hdet (by positivity) (by ring)
    hm hle hk hn ht hav lower good hF coset

/-- Conjugate B by diag(v,u), where u is the inverse of v. -/
def diagonalConjugate (B : Mat R) (u v : R) : Mat R :=
  ((Mat.mk v 0 0 u).mul B).mul (Mat.mk u 0 0 v)

theorem diagonal_entries (B : Mat R) (u v : R) (hu : u * v = 1) :
    (diagonalConjugate B u v).c = B.c * u ^ 2 ∧
    (diagonalConjugate B u v).det = B.det := by
  constructor
  · simp only [diagonalConjugate, Mat.mul]
    ring
  · calc
      _ = (u * v) ^ 2 * B.det := by
        simp only [diagonalConjugate, Mat.mul, Mat.det]
        ring
      _ = _ := by rw [hu, one_pow, one_mul]

private def scalarMat (a : R) (X : Mat R) : Mat R :=
  ⟨a * X.a, a * X.b, a * X.c, a * X.d⟩

private theorem product_identity (X Y Z T : Mat R) :
    (((X.mul T).mul (Y.mul T).adj).mul (Z.mul T)) =
    scalarMat T.det (((X.mul Y.adj).mul Z).mul T) := by
  simp only [Mat.mul, Mat.adj, Mat.det, scalarMat, Mat.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- A common right coset for the successful conjugates gives a single
target set for all triple products. The adjugate introduces one scalar.
Only the size of the original stabilizer and its closure under products
and adjugates are needed. -/
theorem product_coset {U : Type*} (A : U → Mat R) (Z : U → Finset R)
    (G : Finset (Mat R)) (T : Mat R) (hne : G.Nonempty)
    (hmul : ∀ X ∈ G, ∀ Y ∈ G, X.mul Y ∈ G)
    (hadj : ∀ X ∈ G, X.adj ∈ G)
    (hs : ∀ u, ∀ z ∈ Z u, ∃ X ∈ G, (A u).M z = X.mul T) :
    ∃ C : Finset (Mat R), C.Nonempty ∧ C.card ≤ G.card ∧
      ∀ u, ∀ w : Triple R, w.x ∈ Z u → w.y ∈ Z u → w.z ∈ Z u → F (A u) w ∈ C := by
  let f := fun X : Mat R => scalarMat T.det (X.mul T)
  refine ⟨G.image f, hne.image f, card_image_le, ?_⟩
  intro u w hx hy hz
  obtain ⟨X, hX, hx'⟩ := hs u w.x hx
  obtain ⟨Y, hY, hy'⟩ := hs u w.y hy
  obtain ⟨W, hW, hz'⟩ := hs u w.z hz
  refine mem_image.mpr ⟨_, hmul _ (hmul _ hX _ (hadj _ hY)) _ hW, ?_⟩
  rw [F, hx', hy', hz']
  exact (product_identity X Y W T).symm

/-- The right-coset form. Here Z u is the actual set of successful
unipotent parameters, G the stabilizer and T the coset representative.
The last argument is the exclusion estimate for a single unit, together
with membership of the retained triples in the indicated subset of Z³. -/
theorem right_coset_bound [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e) (U : Finset R) (hu : ∀ x, x ∈ U ↔ IsUnit x)
    (A : U → Mat R) (Z : U → Finset R) (G : Finset (Mat R)) (T : Mat R)
    {c d : R} {δ m : ℝ} (hd : IsUnit d)
    (hA : ∀ u : U, (A u).c = c * (u : R) ^ 2)
    (hdet : ∀ u : U, (A u).det = d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 0 ≤ m)
    (hav : (U.card : ℝ) * (δ / 3 * (V.q : ℝ) ^ V.e) ≤ ∑ u, ((Z u).card : ℝ))
    (hne : G.Nonempty) (hmul : ∀ X ∈ G, ∀ Y ∈ G, X.mul Y ∈ G)
    (hadj : ∀ X ∈ G, X.adj ∈ G)
    (index : m * G.card ≤ (V.q : ℝ) ^ (3 * V.e))
    (hs : ∀ u, ∀ z ∈ Z u, ∃ X ∈ G, (A u).M z = X.mul T)
    (keep : ∀ u l, l + 1 ≤ V.e → ∃ S : Finset (Triple R),
      Average.retained ((V.q : ℝ) ^ (V.e - (l+1))) ((Z u).card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ w ∈ S, (w.x ∈ Z u ∧ w.y ∈ Z u ∧ w.z ∈ Z u) ∧
        V.v w.r ≤ l ∧ V.v w.s ≤ l ∧ V.v (w.r + w.s) ≤ l ∧ V.v (D (A u) w) ≤ l) :
    m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * V.v c) := by
  obtain ⟨C, hC, hcard, hF⟩ := product_coset A Z G T hne hmul hadj hs
  have hcos : m * C.card ≤ (V.q : ℝ) ^ (3 * V.e) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard : (C.card : ℝ) ≤ G.card) hm).trans index
  refine V.local_count_units size U hu A C (fun u => (Z u).card) hd hA hdet
    hδ hδ' hm (fun _ => Nat.cast_nonneg _) hav hC hcos ?_
  intro l hl
  choose S lower spec using (fun u => keep u l hl)
  refine ⟨S, lower, fun u w hw => (spec u w hw).2, ?_⟩
  intro u w hw
  obtain ⟨hx, hy, hz⟩ := (spec u w hw).1
  exact hF u w hx hy hz

/-- A determinant-one matrix is determined by its first column and
one more entry. We use whichever first-column entry is a unit. -/
theorem determinant_one_bound [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e) (L : Finset (Mat R))
    (hL : ∀ X ∈ L, X.det = 1) :
    L.card ≤ V.q ^ (3 * V.e) := by
  let code := fun X : Mat R => (X.a, X.c, if V.v X.a = 0 then X.b else X.d)
  have he : Set.InjOn code L.toSet := by
    intro X hx Y hy hxy
    have hdet := (hL X hx).trans (hL Y hy).symm
    have h1 := hL X hx
    obtain ⟨a,b,c,d⟩ := X
    obtain ⟨a',b',c',d'⟩ := Y
    simp only [code, Prod.mk.injEq] at hxy
    simp only [Mat.det] at hdet h1
    obtain ⟨rfl,rfl,hl⟩ := hxy
    by_cases ha : V.v a = 0
    · rw [if_pos ha, if_pos ha] at hl
      subst b'
      have hd : d = d' := ((V.isUnit_iff_zero a).mpr ha).mul_right_inj.mp
        (sub_left_inj.mp hdet)
      rw [hd]
    · rw [if_neg ha, if_neg ha] at hl
      subst d'
      have h := V.sub (a*d) (b*c)
      rw [h1, (V.isUnit_iff_zero _).mp isUnit_one, V.mul, V.mul] at h
      have hh := V.le a
      have hc : V.v c = 0 := by omega
      have hb : b = b' := ((V.isUnit_iff_zero c).mpr hc).mul_left_inj.mp
        (sub_right_inj.mp hdet)
      rw [hb]
  have h := Finset.card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) he
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, size] at h
  rw [mul_comm 3, pow_mul]
  exact h.trans_eq (by ring)

end TriangularFiniteness.Local.Depth

import TriangularFiniteness.LocalCount
import Mathlib.Data.Finset.Union

/-! The three lost residue classes and the lower count in §4. -/
namespace TriangularFiniteness.Local.Depth
open Finset Triple
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] (V : Depth R)

theorem lost_class (d a y : R) (hd : V.v d = 0) (Z : Finset R) (l : ℕ) :
    (Z.filter fun z => l < V.v (d+a*(z-y))).card ≤ V.q^(V.e-(l+1)) := by
  let L := Z.filter fun z => l < V.v (d+a*(z-y))
  change L.card ≤ _
  rcases L.eq_empty_or_nonempty with h | ⟨w,hw⟩
  · simp [h]
  have hw' := (mem_filter.mp hw).2
  have ha := V.sub (d+a*(w-y)) (a*(w-y))
  rw [add_sub_cancel_right, hd, V.mul] at ha
  have he := V.le (d+a*(w-y))
  have va : V.v a = 0 := by omega
  apply V.ball w
  intro z hz
  have hh := V.sub (d+a*(z-y)) (d+a*(w-y))
  rw [show (d+a*(z-y))-(d+a*(w-y)) = a*(z-w) by ring, V.mul, va] at hh
  have := (mem_filter.mp hz).2
  omega

def xs (Z : Finset R) (l : ℕ) (y : R) := Z.filter fun x => V.v (x-y) ≤ l
def zs (A : Mat R) (Z : Finset R) (l : ℕ) (y x : R) :=
  Z.filter fun z => V.v (z-y) ≤ l ∧ V.v ((x-y)+(z-y)) ≤ l ∧ V.v (D A ⟨x,y,z⟩) ≤ l

theorem xs_card (Z : Finset R) (l : ℕ) (y : R) :
    Z.card - V.q^(V.e-(l+1)) ≤ (V.xs Z l y).card := by
  have h := V.ball y (l+1) (Z.filter fun x => ¬ V.v (x-y) ≤ l)
    (fun x hx => Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hx).2))
  have := filter_card_add_filter_neg_card_eq_card (s:=Z) (fun x => V.v (x-y) ≤ l)
  unfold xs
  omega


theorem zs_card (A : Mat R) (hd : V.v A.det = 0) (Z : Finset R) (l : ℕ) (y x : R) :
    Z.card - 3 * V.q^(V.e-(l+1)) ≤ (V.zs A Z l y x).card := by
  let E := Z.filter fun z => l < V.v (z-y)
  let B := Z.filter fun z => l < V.v ((x-y)+(z-y))
  let C := Z.filter fun z => l < V.v (A.det+A.c^2*(x-y)*(z-y))
  have hE : E.card ≤ V.q^(V.e-(l+1)) :=
    V.ball y (l+1) E (fun z hz => (mem_filter.mp hz).2)
  have hB : B.card ≤ V.q^(V.e-(l+1)) := by
    apply V.ball (y-(x-y))
    intro z hz
    rw [show z-(y-(x-y)) = (x-y)+(z-y) by ring]
    exact (mem_filter.mp hz).2
  have hC : C.card ≤ V.q^(V.e-(l+1)) := V.lost_class _ _ _ hd Z l
  have sub : Z ⊆ V.zs A Z l y x ∪ (E ∪ B ∪ C) := by
    intro z hz
    simp only [zs, E,B,C,mem_union,mem_filter,hz,true_and,D,P,r,s,← mul_assoc]
    omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le (E ∪ B) C
  have h'' := card_union_le E B
  omega

def line (A : Mat R) (Z : Finset R) (l : ℕ) (y x : R) : Finset (Triple R) :=
  (V.zs A Z l y x).image fun z => ⟨x,y,z⟩
def row (A : Mat R) (Z : Finset R) (l : ℕ) (y : R) :=
  (V.xs Z l y).biUnion (V.line A Z l y)
def kept (A : Mat R) (Z : Finset R) (l : ℕ) := Z.biUnion (V.row A Z l)
theorem kept_spec {A : Mat R} {Z : Finset R} {l : ℕ} {t : Triple R}
    (ht : t ∈ V.kept A Z l) :
    (t.x ∈ Z ∧ t.y ∈ Z ∧ t.z ∈ Z) ∧
    V.v t.r ≤ l ∧ V.v t.s ≤ l ∧ V.v (t.r+t.s) ≤ l ∧ V.v (D A t) ≤ l := by
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp ht
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact ⟨⟨(mem_filter.mp hx).1,hy,(mem_filter.mp hz).1⟩,(mem_filter.mp hx).2,(mem_filter.mp hz).2⟩

theorem kept_card (A : Mat R) (hd : V.v A.det = 0) (Z : Finset R) (l : ℕ) :
    Z.card * (Z.card - V.q^(V.e-(l+1))) * (Z.card - 3 * V.q^(V.e-(l+1))) ≤
      (V.kept A Z l).card := by
  have rows (y : R) : (Z.card - V.q^(V.e-(l+1))) * (Z.card - 3 * V.q^(V.e-(l+1))) ≤
      (V.row A Z l y).card := by
    unfold row
    rw [card_biUnion]
    · apply (Nat.mul_le_mul_right _ (V.xs_card Z l y)).trans
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x _
      unfold line
      rw [card_image_of_injective _ (fun _ _ h => congrArg Triple.z h)]
      exact V.zs_card A hd Z l y x
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro t hi hj
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      obtain ⟨w,_,hw⟩ := mem_image.mp hj
      exact hij (congrArg Triple.x hw).symm
  unfold kept
  rw [card_biUnion]
  · rw [mul_assoc, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun y _ => rows y)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro t hi hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨x',_,hx'⟩ := mem_biUnion.mp hj
    obtain ⟨w,_,hw⟩ := mem_image.mp hx'
    exact hij (congrArg Triple.y hw).symm


private theorem diff_real (a b : ℕ) :
    ((a-b:ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

/-- §4, starting from the successful subsets in a single triangular coset.
The density, the subgroup size bound and the truncated valuation laws
are inputs. The proof chooses its own depth, constructs the retained sets,
and bounds the fibres of their products. -/
theorem local_estimate [Fintype R] [Nontrivial R]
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
    : m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * V.v c) := by
  apply V.right_coset_bound size U hu A Z G T hd hA hdet hδ hδ' hm hav hne hmul hadj index hs
  intro u l _
  refine ⟨V.kept (A u) (Z u) l, ?_, fun _ hw => V.kept_spec hw⟩
  have hh := V.kept_card (A u) (by rw [hdet]; exact (V.isUnit_iff_zero d).mp hd) (Z u) l
  have cast := Nat.cast_le (α := ℝ) |>.mpr hh
  simp only [Nat.cast_mul, diff_real, Nat.cast_pow, Nat.cast_ofNat] at cast
  exact cast

end
end TriangularFiniteness.Local.Depth

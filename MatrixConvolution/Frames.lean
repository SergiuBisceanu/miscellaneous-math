import MatrixConvolution.Table
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Any collection of linear identity-frame tests recovers the canonical
coefficient table. At minimum dimension the tests give a change of basis. -/

noncomputable section
namespace MatrixConvolution.Plane.Frames
open Classical

variable {X H V O K E : Type} {m n : ℕ} (D : Plane X H V O)
variable [Field K] [AddCommGroup E] [Module K E]

def weight (P : Grid m n (X → K)) (x : D.Rect m n) : K :=
  ∏ i, ∏ j, P i j (x.val i j)

/-- Each entry of the function block is a single point mass. -/
def point (x : D.Rect m n) : Grid m n (X → K) :=
  fun i j z => if z = x.val i j then 1 else 0

theorem weight_point (x y : D.Rect m n) :
    weight D (point (K := K) D x) y = if y = x then (1 : K) else 0 := by
  by_cases e : y = x
  · subst y
    simp [weight, point]
  rw [if_neg e]
  have h : y.val ≠ x.val := fun h => e (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [point, hj]))

variable [Fintype X] (I : Units D.v) (J : Units D.h)

def framedSum (P : Grid m n (X → K)) (s : D.Profiles m n) : K :=
  ∑ x : D.Rect m n, if D.framed I J s.val (D.record x) then weight D P x else 0

theorem framedSum_eq (P : Grid m n (X → K)) (s : D.Profiles m n) :
    framedSum D I J P s = D.table (weight D P) s := by
  unfold framedSum table total
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [D.frame_iff, ← Subtype.val_inj]
  rfl

theorem framedSum_point (x : D.Rect m n) (s : D.Profiles m n) :
    framedSum D I J (point (K := K) D x) s =
      if D.framed I J s.val (D.record x) then 1 else 0 := by
  unfold framedSum
  rw [Finset.sum_eq_single x]
  · simp [weight_point]
  · intro y _ h
    simp [weight_point, h]
  · simp

/-- The canonical table satisfies every stipulated frame test. -/
theorem canonical (P : Grid m n (X → K)) (s : D.Profiles m n) :
    (LinearMap.proj s : (D.Profiles m n → K) →ₗ[K] K) (D.table (weight D P)) =
      framedSum D I J P s := (framedSum_eq D I J P s).symm

variable (encode : Grid m n (X → K) → E)
    (tests : D.Profiles m n → E →ₗ[K] K)
    (correct : ∀ s P, tests s (encode P) = framedSum D I J P s)

include correct

/-- All tests are taken at once. The encoding need not be linear. -/
theorem recover (P : Grid m n (X → K)) :
    LinearMap.pi tests (encode P) = D.table (weight D P) := by
  funext s
  rw [LinearMap.pi_apply, correct, framedSum_eq]

theorem onto : Function.Surjective (LinearMap.pi tests) := by
  intro g
  choose x hx using (Set.rangeFactorization_surjective
    (f := D.record (m := m) (n := n)))
  refine ⟨∑ s, g s • encode (point D (x s)), ?_⟩
  funext t
  rw [LinearMap.pi_apply, map_sum]
  refine (Finset.sum_eq_single t ?_ ?_).trans ?_
  · intro s _ h
    rw [map_smul, correct, framedSum_point, D.frame_iff]
    have hn : D.record (x s) ≠ t.val := by
      rw [show D.record (x s) = s.val from congrArg Subtype.val (hx s)]
      exact fun he => h (Subtype.ext he)
    simp [hn]
  · simp
  · rw [map_smul, correct, framedSum_point, D.frame_iff]
    rw [if_pos (show D.record (x t) = t.val from congrArg Subtype.val (hx t))]
    simp

variable [Module.Finite K E]

theorem lower_bound : Fintype.card (D.Profiles m n) ≤ Module.finrank K E := by
  refine D.frame_rank I J (fun x => encode (point D x)) tests ?_
  intro s x
  rw [correct, framedSum_point]

theorem bijective_at_equality (hdim : Module.finrank K E = Fintype.card (D.Profiles m n)) :
    Function.Bijective (LinearMap.pi tests) := by
  have he := hdim.trans (Module.finrank_pi K).symm
  have hs := onto D I J encode tests correct
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

theorem change_of_coordinates (hdim : Module.finrank K E = Fintype.card (D.Profiles m n)) :
    ∃ e : E ≃ₗ[K] (D.Profiles m n → K), ∀ P, e (encode P) = D.table (weight D P) :=
  ⟨LinearEquiv.ofBijective (LinearMap.pi tests)
    (bijective_at_equality D I J encode tests correct hdim), recover D I J encode tests correct⟩

omit [Module.Finite K E] in
/-- Theorem B. The readouts are linear. No linearity assumption is
made on the encoding, nor any finiteness assumption on its codomain. -/
theorem theorem_B :
    (Fintype.card (D.Profiles m n) : Cardinal) ≤ Module.rank K E ∧
    (Module.rank K E = (Fintype.card (D.Profiles m n) : Cardinal) ↔
      ∃ e : E ≃ₗ[K] (D.Profiles m n → K), ∀ P, e (encode P) = D.table (weight D P)) := by
  have hr : Module.rank K (D.Profiles m n → K) = (Fintype.card (D.Profiles m n) : Cardinal) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hr]
    exact (LinearMap.pi tests).rank_le_of_surjective (onto D I J encode tests correct)
  · intro h
    letI := Module.finite_of_rank_eq_nat h
    apply change_of_coordinates D I J encode tests correct
    rw [← Module.finrank_eq_rank] at h
    exact Nat.cast_injective h
  · rintro ⟨e, _⟩
    exact e.rank_eq.trans hr

end MatrixConvolution.Plane.Frames

namespace MatrixConvolution

/-- The three arrays from the unital interchange argument.
Associativity is unnecessary. -/
theorem two_units {A : Type*} (H V : A → A → A) (h v : A)
    (hl : ∀ x, H h x = x) (hr : ∀ x, H x h = x)
    (vl : ∀ x, V v x = x) (vr : ∀ x, V x v = x)
    (interchange : ∀ a b c d, V (H a b) (H c d) = H (V a c) (V b d)) :
    v = h ∧ H = V ∧ ∀ x y, H x y = H y x := by
  have e : v = h := by simpa only [hl, hr, vl, vr] using interchange h v v h
  subst v
  have he : ∀ x y, V x y = H x y := by
    intro x y
    simpa only [hl, hr, vl, vr] using interchange x h h y
  refine ⟨rfl, funext fun x => funext fun y => (he x y).symm, ?_⟩
  intro x y
  have hh : V x y = H y x := by
    simpa only [hl, hr, vl, vr] using interchange h x y h
  exact (he x y).symm.trans hh

end MatrixConvolution

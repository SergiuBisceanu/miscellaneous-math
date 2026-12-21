import Clusters.Witness

namespace Clusters

/-- The factors are ordered so that each subtraction is exact on natural
numbers whenever the three strict triangle inequalities hold. -/
def heronProduct {R : Type*} [Add R] [Sub R] [Mul R] (x y z : R) : R :=
  (x + y + z) * (y + z - x) * (x + z - y) * (x + y - z)

structure PrimitiveHeronian (s : Shape) : Prop where
  positive : 0 < s.1
  first_le : s.1 ≤ s.2.1
  second_le : s.2.1 ≤ s.2.2
  triangle : s.2.2 < s.1 + s.2.1
  primitive : Nat.gcd s.1 (Nat.gcd s.2.1 s.2.2) = 1
  area : ∃ A : ℕ, 0 < A ∧
    heronProduct s.1 s.2.1 s.2.2 = 16 * A^2 ∧
    heronProduct (s.1 : ℤ) s.2.1 s.2.2 = 16 * (A : ℤ)^2

def checkShape (s : Shape) (A : ℕ) : Bool :=
  let (x, y, z) := s
  decide (0 < x) && decide (x ≤ y) && decide (y ≤ z) && decide (z < x + y) &&
    (Nat.gcd x (Nat.gcd y z) == 1) && decide (0 < A) && (heronProduct x y z == 16 * A^2)

/-- The two lists must end together. Each supplied area is checked in place. -/
noncomputable def checkLibrary : List Shape → List ℕ → Bool
  | [], [] => true
  | s :: lib, a :: areas => checkShape s a && checkLibrary lib areas
  | _, _ => false

theorem checkShape_sound {s : Shape} {A : ℕ} (h : checkShape s A = true) :
    PrimitiveHeronian s := by
  obtain ⟨x, y, z⟩ := s
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hx, hxy⟩, hyz⟩, ht⟩, hg⟩, ha⟩, he⟩ := h
  refine ⟨hx, hxy, hyz, ht, hg, A, ha, he, ?_⟩
  have h₁ : x ≤ y + z := by omega
  have h₂ : y ≤ x + z := by omega
  have hc := congrArg (fun n : ℕ => (n : ℤ)) he
  simpa only [heronProduct, Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub ht.le,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hc

theorem checkLibrary_certificate {lib : List Shape} {areas : List ℕ}
    (h : checkLibrary lib areas = true) :
    lib.length = areas.length ∧ ∀ s ∈ lib, PrimitiveHeronian s := by
  induction lib generalizing areas with
  | nil =>
    cases areas with
    | nil => simp
    | cons => contradiction
  | cons s lib ih =>
    cases areas with
    | nil => contradiction
    | cons a areas =>
      obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨he, hall⟩ := ih ht
      refine ⟨by simp [he], ?_⟩
      intro t hmem
      rcases List.mem_cons.mp hmem with rfl | hin
      · exact checkShape_sound hs
      · exact hall t hin

theorem checkLibrary_sound {lib : List Shape} {areas : List ℕ}
    (h : checkLibrary lib areas = true) : ∀ s ∈ lib, PrimitiveHeronian s :=
  (checkLibrary_certificate h).2

end Clusters

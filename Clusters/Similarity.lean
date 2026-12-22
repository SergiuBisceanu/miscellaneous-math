import Clusters.Count

namespace Clusters.Hull
open scoped Classical

/-- A similarity of the finite views may reverse orientation. Label 7 is
the pole, so its stored coordinate plays no role. -/
def SimilarViews (z w : Fin 8 → ℂ) : Prop :=
  ∃ (e : Equiv.Perm (Fin 8)) (a b : ℂ), e 7 = 7 ∧ a ≠ 0 ∧
    ((∀ i, i ≠ 7 → w (e i) = a * z i + b) ∨
     (∀ i, i ≠ 7 → w (e i) = a * star (z i) + b))

private theorem turn_star_rev (a b c : ℂ) :
    turn (star a) (star b) (star c) = turn b a c := by
  simp only [turn, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem edge_star_rev (z : Fin 8 → ℂ) (p q r : Fin 8) :
    edge (fun i => star (z i)) p q r ↔ edge z p r q := by
  simp only [edge, turn_star_rev]
  constructor
  · rintro ⟨hq, hr, hqr, h⟩
    exact ⟨hr, hq, hqr.symm, fun t ht htr htq => h t ht htq htr⟩
  · rintro ⟨hr, hq, hrq, h⟩
    exact ⟨hq, hr, hrq.symm, fun t ht htq htr => h t ht htr htq⟩

/-- Reflection reverses each directed supporting edge. -/
theorem degree_star (z : Fin 8 → ℂ) : degree (fun i => star (z i)) 7 = degree z 7 := by
  have h (f : Fin 8 → ℂ) : view f 7 = f := by ext i; simp [view]
  simp only [degree, h, edge_star_rev]
  exact Finset.sum_comm

theorem similar_degree {z w : Fin 8 → ℂ} (h : SimilarViews z w) :
    degree z 7 = degree w 7 := by
  obtain ⟨e, a, b, he, ha, h | h⟩ := h
  · exact chart_degree z w 7 e he a b ha (by simpa [view] using h)
  · rw [← degree_star z]
    exact chart_degree (fun i => star (z i)) w 7 e he a b ha (by simpa [view] using h)

end Clusters.Hull

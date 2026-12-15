import TriangularFiniteness.TriangleOrders
import TriangularFiniteness.Spherical
import TriangularFiniteness.Euclidean
import TriangularFiniteness.DVRTheorem

/-! The finite triangle group alternative, and its application at each
of the test quotients in the proof of Theorem B. -/
namespace TriangularFiniteness.ProductAction
open TestImage

theorem triangle_alternative : TriangleAlternative := by
  intro Q groupQ finQ t prod gen sum
  obtain ⟨a,b,c,h,hab,hbc⟩ := (Triangle.of_range t prod gen sum).sort
  have pow {x : Q} {m : ℕ} (e : orderOf x = m) : x^m = 1 := by
    rw [← e,pow_orderOf_eq_one]
  have last {m : ℕ} (e : orderOf c = m) : (a*b)^m = 1 := by
    rw [eq_inv_of_mul_eq_one_left h.prod,inv_pow,pow e,inv_one]
  rcases Triangle.cases_of_sum (orderOf_pos a) hab hbc h.sum with
    ha | ⟨ha,hb⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact .inr (cyclic a b h.generate (by simpa using pow ha))
  · exact .inr (euclidean a b h.generate (.inl ⟨pow ha,pow hb⟩))
  · rcases hc with h3|h4|h5|h6
    · exact .inl (spherical a b h.generate ⟨pow ha,pow hb,.inl (last h3)⟩)
    · exact .inl (spherical a b h.generate ⟨pow ha,pow hb,.inr (.inl (last h4))⟩)
    · exact .inl (spherical a b h.generate ⟨pow ha,pow hb,.inr (.inr (last h5))⟩)
    · exact .inr (euclidean a b h.generate (.inr (.inl ⟨pow ha,pow hb,last h6⟩)))
  · exact .inr (euclidean a b h.generate (.inr (.inr (.inl ⟨pow ha,pow hb,last hc⟩))))
  · exact .inr (euclidean a b h.generate (.inr (.inr (.inr ⟨pow ha,pow hb,last hc⟩))))

namespace DVR
variable {G J : Type} [Group G] {L : J → Level} {t : Fin 3 → G}

theorem degree_bound [Fintype J] (D : Data L t) (A : Action G)
    (g : ℕ) (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) :=
  D.degree_bound triangle_alternative A g rh

theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Level}
      {x : Fin 3 → H}, Data F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - B * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 :=
  Data.genus_bound triangle_alternative ε he

theorem finite_markings (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Level) (x : Fin 3 → H) (_ : Data F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} :=
  Data.finite_markings triangle_alternative g

end DVR
end TriangularFiniteness.ProductAction

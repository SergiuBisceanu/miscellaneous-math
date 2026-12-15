import TriangularFiniteness.ProductTheorem

/-!
Sorting the branch orders without assuming that two generators commute.
A cyclic shift preserves the product relation. Reversing the orientation
also inverts each generator.
-/
namespace TriangularFiniteness.ProductAction
namespace Triangle
open TestImage

def Cases (m n k : ℕ) : Prop :=
  m = 1 ∨ (m = 2 ∧ n = 2) ∨ (m = 2 ∧ n = 3 ∧ (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6)) ∨
    (m = 2 ∧ n = 4 ∧ k = 4) ∨ (m = 3 ∧ n = 3 ∧ k = 3)

theorem cases_of_sum {m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hnk : n ≤ k)
    (hs : 1 ≤ 1 / (m : ℝ) + 1 / (n : ℝ) + 1 / (k : ℝ)) : Cases m n k := by
  have inv_le {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
      1 / (y : ℝ) ≤ 1 / (x : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)
  have cut {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (h : 1 / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ) < 1) :
      ¬ (a ≤ m ∧ b ≤ n ∧ c ≤ k) := by
    rintro ⟨x,y,z⟩
    exact (not_le_of_gt h) (hs.trans (add_le_add (add_le_add (inv_le ha x) (inv_le hb y))
      (inv_le hc z)))
  have h₁ := cut (a := 3) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by norm_num)
  have h₂ := cut (a := 2) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by norm_num)
  have h₃ := cut (a := 2) (b := 3) (c := 7) (by decide) (by decide) (by decide) (by norm_num)
  unfold Cases
  omega

variable {Q : Type} [Group Q]

structure Triple (a b c : Q) : Prop where
  prod : a*b*c = 1
  gen : ∀ H : Subgroup Q, a ∈ H → b ∈ H → c ∈ H → H = ⊤
  sum : 1 ≤ 1 / (orderOf a : ℝ) + 1 / (orderOf b : ℝ) + 1 / (orderOf c : ℝ)

namespace Triple
variable {a b c : Q} (h : Triple a b c)

include h in
theorem rotate : Triple b c a where
  prod := by
    have e := h.prod
    rw [mul_assoc] at e
    rw [eq_inv_of_mul_eq_one_right e,inv_mul_cancel]
  gen H hb hc ha := h.gen H ha hb hc
  sum := by linarith [h.sum]

include h in
theorem flip : Triple c⁻¹ b⁻¹ a⁻¹ where
  prod := by rw [← mul_inv_rev,← mul_inv_rev,← mul_assoc,h.prod,inv_one]
  gen H hc hb ha := h.gen H (H.inv_mem_iff.mp ha) (H.inv_mem_iff.mp hb) (H.inv_mem_iff.mp hc)
  sum := by simp only [orderOf_inv]; linarith [h.sum]

include h in
theorem generate : Subgroup.closure {a,b} = ⊤ := by
  have ha : a ∈ Subgroup.closure ({a,b} : Set Q) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({a,b} : Set Q) := Subgroup.subset_closure (by simp)
  refine h.gen _ ha hb ?_
  rw [eq_inv_of_mul_eq_one_right h.prod]
  exact Subgroup.inv_mem _ (Subgroup.mul_mem _ ha hb)

def Ordered (Q : Type) [Group Q] : Prop :=
  ∃ x y z : Q, Triple x y z ∧ orderOf x ≤ orderOf y ∧ orderOf y ≤ orderOf z

include h in
theorem sort : Ordered Q := by
  rcases le_total (orderOf a) (orderOf b) with ab | ba
  · rcases le_total (orderOf b) (orderOf c) with bc | cb
    · exact ⟨_,_,_,h,ab,bc⟩
    rcases le_total (orderOf a) (orderOf c) with ac | ca
    · exact ⟨_,_,_,h.flip.rotate.rotate,by simpa using ac,by simpa using cb⟩
    exact ⟨_,_,_,h.rotate.rotate,ca,ab⟩
  rcases le_total (orderOf a) (orderOf c) with ac | ca
  · exact ⟨_,_,_,h.flip.rotate,by simpa using ba,by simpa using ac⟩
  rcases le_total (orderOf b) (orderOf c) with bc | cb
  · exact ⟨_,_,_,h.rotate,bc,ca⟩
  exact ⟨_,_,_,h.flip,by simpa using cb,by simpa using ba⟩

end Triple

theorem of_range (x : Fin 3 → Q) (h : x 0 * x 1 * x 2 = 1)
    (gen : Subgroup.closure (Set.range x) = ⊤)
    (hs : 1 ≤ ∑ i, 1 / (orderOf (x i) : ℝ)) : Triple (x 0) (x 1) (x 2) where
  prod := h
  gen H a b c := by
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact a
    · exact b
    · exact c
  sum := by simpa [Fin.sum_univ_succ,add_assoc] using hs

end Triangle
end TriangularFiniteness.ProductAction

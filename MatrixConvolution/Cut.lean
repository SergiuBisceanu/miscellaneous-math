import MatrixConvolution.Table

namespace MatrixConvolution.Plane
open Classical
noncomputable section

variable {X H V O K : Type} {m n p : ℕ} (D : Plane X H V O)
abbrev good (r : D.Rect m n × D.Rect p n) := seam (D.record r.1) (D.record r.2)
abbrev Pieces (m n p : ℕ) := {r : D.Rect m n × D.Rect p n // D.good r}
def combine (r : D.Pieces m n p) := D.stack r.val.1 r.val.2 r.property

theorem bijection : Function.Bijective (D.combine (m := m) (n := n) (p := p)) := by
  constructor
  · intro r s e
    have h := split_unique r.val.1.val r.val.2.val s.val.1.val s.val.2.val (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · intro z
    obtain ⟨x,y,h,e⟩ := D.split_exists (m := m) (p := p) z
    exact ⟨⟨(x,y),h⟩,Subtype.ext e⟩

variable [Field K] [Fintype X]

/-- An arbitrary readout on the merged record agrees with the direct
array sum. In particular take a delta test at any desired output. -/
theorem full_cut (ha : D.v.associative) (f : D.Rect m n → K) (g : D.Rect p n → K)
    (F : D.Rect (m+1+p) n → K) (hf : ∀ r : D.Pieces m n p, F (D.combine r) = f r.val.1 * g r.val.2)
    (test : Summary X H V (m+1+p) n → K) :
    (∑ i : D.Profiles m n, D.table f i * ∑ j : D.Profiles p n, D.table g j *
        (if seam i.val j.val then test (D.merged i.val j.val) else 0)) =
    ∑ z, F z * test (D.record z) := by
  rw [D.algorithm]
  let w (r : D.Rect m n × D.Rect p n) :=
    f r.1 * g r.2 * (if D.good r then test (D.merged (D.record r.1) (D.record r.2)) else 0)
  rw [← Fintype.sum_prod_type w, ← Fintype.sum_subtype_add_sum_subtype D.good w]
  have zero : ∑ r : {r : D.Rect m n × D.Rect p n // ¬ D.good r}, w r.val = 0 := by
    exact Finset.sum_eq_zero fun r _ => by simp only [w, if_neg r.property, mul_zero]
  rw [zero,add_zero]
  refine Fintype.sum_equiv (Equiv.ofBijective _ D.bijection) _ _ ?_
  intro r
  change w r.val = F (D.combine r) * test (D.record (D.combine r))
  unfold w
  rw [if_pos r.property,hf]
  unfold combine
  rw [D.read_stack ha]

omit [Fintype X] in
theorem weights (f : Grid m n (X → K)) (g : Grid p n (X → K))
    (r : D.Pieces m n p) :
    (∏ i, ∏ j, stitch f g i j ((D.combine r).val i j)) =
      (∏ i, ∏ j, f i j (r.val.1.val i j)) * (∏ i, ∏ j, g i j (r.val.2.val i j)) := by
  refine (Fin.prod_univ_add (a := m+1) (b := p+1)
    (fun i => ∏ j, stitch f g i j ((D.combine r).val i j))).trans ?_
  simp only [combine, stack, stitch, Fin.append_left, Fin.append_right]

theorem cut_formula (ha : D.v.associative) (f : Grid m n (X → K)) (g : Grid p n (X → K))
    (test : Summary X H V (m+1+p) n → K) :
    (∑ i : D.Profiles m n, D.table (fun x => ∏ a, ∏ b, f a b (x.val a b)) i *
     ∑ j : D.Profiles p n, D.table (fun y => ∏ a, ∏ b, g a b (y.val a b)) j *
       (if seam i.val j.val then test (D.merged i.val j.val) else 0)) =
    ∑ z : D.Rect (m+1+p) n, (∏ a, ∏ b, stitch f g a b (z.val a b)) * test (D.record z) :=
  D.full_cut ha _ _ _ (D.weights f g) test

end
end MatrixConvolution.Plane

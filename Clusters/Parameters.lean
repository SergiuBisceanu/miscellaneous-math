import Clusters.Nine

namespace Clusters.Hull

/-- Ratios of the three segments joining opposite midpoints. The order
of the first four marks specifies which segment gives the unit. -/
noncomputable def parameters (o u v w : ℂ) : ℂ × ℂ :=
  ((u+v-w-o)/(v+w-u-o), (u+w-v-o)/(v+w-u-o))

private theorem recover (a b m t : ℂ) (hm : m ≠ 0) :
    parameters t (m*(a+b)+t) (m*(a+1)+t) (m*(b+1)+t) = (a,b) := by
  have hn : m*(a+1)+t+(m*(b+1)+t)-(m*(a+b)+t)-t ≠ 0 := by
    convert mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) hm using 1
    ring
  unfold parameters
  exact Prod.ext ((div_eq_iff hn).2 (by ring)) ((div_eq_iff hn).2 (by ring))

/-- With c = 1, any one similarity class admits only finitely many
parameter pairs, allowing arbitrary relabeling and reflection. -/
theorem finite_parameters (z : Fin 8 → ℂ) :
    {p : ℂ × ℂ | SimilarViews (marked p.1 p.2 1) z}.Finite := by
  let f : Equiv.Perm (Fin 8) × Bool → ℂ × ℂ := fun (e, flip) =>
    let w := fun i => if flip then star (z (e i)) else z (e i)
    parameters (w 0) (w 1) (w 2) (w 3)
  apply (Set.finite_range f).subset
  rintro ⟨a,b⟩ ⟨e,m,t,_,hm,h | h⟩
  · refine ⟨(e,false), ?_⟩
    change parameters (z (e 0)) (z (e 1)) (z (e 2)) (z (e 3)) = (a,b)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    change parameters (m*0+t) _ _ _ = (a,b)
    rw [mul_zero, zero_add]
    exact recover a b m t hm
  · refine ⟨(e,true), ?_⟩
    change parameters (star (z (e 0))) (star (z (e 1))) (star (z (e 2)))
      (star (z (e 3))) = (a,b)
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    simp only [star_add, star_mul', star_star]
    change parameters (star m*0+star t) _ _ _ = (a,b)
    rw [mul_zero, zero_add]
    exact recover a b (star m) (star t) (star_ne_zero.mpr hm)

/-- In particular, no finite list of pictures covers infinitely many
distinct normalized pairs. -/
theorem finite_cover {s : Set (ℂ × ℂ)} {l : Set (Fin 8 → ℂ)} (hl : l.Finite)
    (h : ∀ p ∈ s, ∃ z ∈ l, SimilarViews (marked p.1 p.2 1) z) : s.Finite := by
  apply (hl.biUnion fun z _ => finite_parameters z).subset
  intro p hp
  obtain ⟨z, hz, hs⟩ := h p hp
  exact Set.mem_biUnion hz hs

end Clusters.Hull

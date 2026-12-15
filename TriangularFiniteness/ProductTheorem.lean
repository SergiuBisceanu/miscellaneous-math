import TriangularFiniteness.TestSize

/-! Theorem B relative to the classical finite triangle group alternative.
    This input makes no reference to projective groups or to their actions.
    In particular, hyperbolicity of the reductions is now a conclusion. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open TestImage

/-- The external triangle-group fact in §5. A finite quotient of a
    spherical or Euclidean triangle group has at most sixty elements or
    is metabelian. This includes the case of a cyclic image. -/
def TriangleAlternative : Prop :=
  ∀ {Q : Type} [Group Q] [Finite Q] (x : Fin 3 → Q),
    x 0 * x 1 * x 2 = 1 → Subgroup.closure (Set.range x) = ⊤ →
    1 ≤ (∑ i, 1 / (orderOf (x i) : ℝ)) →
      Nat.card Q ≤ 60 ∨ ∀ a b c d : Q,
        bracket a b * bracket c d = bracket c d * bracket a b

variable {G J : Type} [Group G]

/-- The product inclusions are encoded by joint faithfulness and the
    presence, independently, of every special class at each coordinate. -/
structure ProductTriple (D : J → Truncated G) (t : Fin 3 → G) : Prop where
  faithful : ∀ g h : G, (∀ j, (D j).proj g = (D j).proj h) → g = h
  supported : ∀ k (s : SL (D k).R), ∃ g : G,
    (D k).proj g = (D k).special s ∧ ∀ j, j ≠ k → (D j).proj g = 1
  product : t 0 * t 1 * t 2 = 1
  gen : Subgroup.closure (Set.range t) = ⊤

namespace ProductTriple

variable {D : J → Truncated G} {t : Fin 3 → G} (H : ProductTriple D t)

include H in
theorem present (k : J) : (D k).Present := by
  intro s
  obtain ⟨g,hg,_⟩ := H.supported k s
  exact ⟨g,hg⟩

include H in
theorem generates {Q : Type} [Group Q] (f : G →* Q) (hf : Function.Surjective f) :
    Subgroup.closure (Set.range (fun i => f (t i))) = ⊤ := by
  let S := Subgroup.closure (Set.range (fun i => f (t i)))
  have hs : Subgroup.closure (Set.range t) ≤ S.comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change f (t i) ∈ S
    exact Subgroup.subset_closure ⟨i,rfl⟩
  rw [H.gen] at hs
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := hf x
  exact hs (Subgroup.mem_top g)

include H in
theorem hyperbolic (alt : TriangleAlternative) (k : J) (hd : (D k).depth ≤ (D k).V.e) :
    (D k).Hyperbolic t := by
  let f := (D k).red.rangeRestrict
  have hp : f (t 0) * f (t 1) * f (t 2) = 1 := by
    rw [← map_mul,← map_mul,H.product,map_one]
  have ho (i) : orderOf ((D k).red (t i)) = orderOf (f (t i)) :=
    Subgroup.orderOf_coe (f (t i))
  unfold Truncated.Hyperbolic
  simp only [ho]
  by_contra! h
  rcases alt (fun i => f (t i)) hp (H.generates f (D k).red.rangeRestrict_surjective) h
    with hsize | hab
  · exact (not_le_of_gt ((D k).large (H.present k) hd)) hsize
  obtain ⟨a,b,c,hne⟩ := (D k).noncommuting (H.present k) hd
  exact hne (congrArg (fun z : (D k).red.range => z.val) (hab (f a) (f b) (f a) (f c)))

include H in
theorem matrix (alt : TriangleAlternative) : MatrixTriple D t :=
  ⟨H.faithful,H.supported,H.product,H.gen,H.hyperbolic alt⟩

def full (alt : TriangleAlternative) : FullTriple (Truncated.places D) t :=
  (H.matrix alt).full

include H in
theorem degree_bound [Fintype J] (alt : TriangleAlternative) (A : Action G) (g : ℕ)
    (rh : Hurwitz A t g) :
    (A.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((g : ℝ) - 1)) :=
  (H.matrix alt).degree_bound A g rh

theorem genus_bound (alt : TriangleAlternative) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H I : Type} [Group H] [Fintype I] {F : I → Truncated H}
      {x : Fin 3 → H}, ProductTriple F x → ∀ A : Action H, ∀ g : ℕ, Hurwitz A x g →
      (A.n : ℝ) / 42 - B * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (g : ℝ) - 2 := by
  obtain ⟨B,hB,bound⟩ := MatrixTriple.genus_bound ε he
  exact ⟨B,hB,fun {_ _} _ _ {_ _} M => bound (M.matrix alt)⟩

theorem finite_markings (alt : TriangleAlternative) (g : ℕ) :
    Set.Finite {p : Tower.Labelled | ∃ (H I : Type) (_ : Group H) (_ : Fintype I)
      (F : I → Truncated H) (x : Fin 3 → H) (_ : ProductTriple F x)
      (A : Action H) (h : ℕ), h ≤ g ∧ Hurwitz A x h ∧ marked A x = p} := by
  apply (MatrixTriple.finite_markings g).subset
  rintro p ⟨H,I,hg,hi,F,x,d,A,h,hle,rh,rfl⟩
  exact ⟨H,I,hg,hi,F,x,d.matrix alt,A,h,hle,rh,rfl⟩

end ProductTriple
end
end TriangularFiniteness.ProductAction

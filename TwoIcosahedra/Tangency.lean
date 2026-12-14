import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
The linear algebra of the two tangency tests. All forms are bilinear, including
over the complex numbers. In particular no complex conjugation occurs.
-/

namespace TwoIcosahedra

open Module LinearMap
open scoped Matrix Pointwise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A normal is null precisely when the Gram matrix of a basis of its
orthogonal hyperplane is singular. No diagonalisation of the form is needed. -/
theorem gram_det_zero_iff_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (F : V) (hF : F ≠ 0) (v : Basis ι K (B.orthogonal (K ∙ F))) :
    (Matrix.of fun i j => B (v i : V) (v j : V)).det = 0 ↔ B F F = 0 := by
  let W := B.orthogonal (K ∙ F)
  have he : (Matrix.of fun i j => B (v i : V) (v j : V)) =
      BilinForm.toMatrix v (B.restrict W) := by
    ext i j
    rw [Matrix.of_apply, BilinForm.toMatrix_apply]
    rfl
  rw [he]
  apply not_iff_not.mp
  rw [← ne_eq, ← BilinForm.nondegenerate_iff_det_ne_zero]
  constructor
  · intro h hnull
    have hm : F ∈ W := by
      unfold W
      rw [BilinForm.orthogonal_span_singleton_eq_toLin_ker, LinearMap.mem_ker]
      exact hnull
    have hz : (⟨F, hm⟩ : W) = 0 :=
      h _ fun y => y.property F (Submodule.mem_span_singleton_self F)
    exact hF (congrArg Subtype.val hz)
  · exact B.restrict_nondegenerate_orthogonal_spanSingleton hn hs.isRefl

section Redundant

variable [FiniteDimensional K V]

/-- Redundant columns do not change the rank of the restricted form.
The column map is evaluation on the given family. -/
theorem gram_rank_add_radical {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (v : ι → V)
    (W : Submodule K V) (hv : Submodule.span K (Set.range v) = W) :
    (Matrix.of fun i j => B (v i) (v j)).rank +
      finrank K ↥(W ⊓ B.orthogonal W) = finrank K W := by
  let L : V →ₗ[K] (ι → K) := LinearMap.pi fun i => B (v i)
  have hk : LinearMap.ker L = B.orthogonal W := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have ht : W ≤ LinearMap.ker (B x) := by
        rw [← hv, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hs.eq]
        exact congrFun hx i
      intro y hy
      exact hs.isRefl _ _ (LinearMap.mem_ker.mp (ht hy))
    · intro hx
      rw [LinearMap.mem_ker]
      funext i
      exact hx (v i) (hv ▸ Submodule.subset_span (Set.mem_range_self i))
  have hr : Submodule.span K (Set.range (Matrix.of fun i j => B (v i) (v j)).col) =
      LinearMap.range (L.domRestrict W) := by
    rw [LinearMap.range_domRestrict, ← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  have he := (L.domRestrict W).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq W, LinearMap.ker_domRestrict, Submodule.map_comap_eq,
    Submodule.range_subtype, hk] at he
  rw [Matrix.rank_eq_finrank_span_cols, hr]
  exact he

/-- In dimension ten, a family spanning the orthogonal complement of a
nonzero cubic has Gram rank eight or nine, even with repeated columns. -/
theorem twelve_axis_rank (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hdim : finrank K V = 10) (F : V) (hF : F ≠ 0) (v : Fin 12 → V)
    (hv : Submodule.span K (Set.range v) = B.orthogonal (K ∙ F))
    [Decidable (B F F = 0)] :
    (Matrix.of fun i j => B (v i) (v j)).rank = if B F F = 0 then 8 else 9 := by
  have hr := gram_rank_add_radical B hs v _ hv
  rw [BilinForm.orthogonal_orthogonal hn hs.isRefl, BilinForm.finrank_orthogonal hn hs.isRefl,
    hdim, finrank_span_singleton hF] at hr
  split
  · next h =>
      have hle : (K ∙ F) ≤ B.orthogonal (K ∙ F) := by
        rw [Submodule.span_singleton_le_iff_mem,
          BilinForm.orthogonal_span_singleton_eq_toLin_ker, LinearMap.mem_ker]
        exact h
      rw [inf_eq_right.mpr hle, finrank_span_singleton hF] at hr
      omega
  · next h =>
      rw [inf_comm, BilinForm.span_singleton_inf_orthogonal_eq_bot (B := B) (x := F) h,
        finrank_bot] at hr
      omega

/-- For the twelve cubed axes, the input is uniqueness of the common
orthogonal cubic and the tensor identity for two pure cubes. -/
theorem twelve_axis_cubic_rank
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hdim : finrank K V = 10) (F : V) (hF : F ≠ 0) (v : Fin 12 → V)
    (u : Fin 12 → Fin 3 → K) (heval : ∀ i j, B (v i) (v j) = (u i ⬝ᵥ u j) ^ 3)
    (huniq : B.orthogonal (Submodule.span K (Set.range v)) = K ∙ F)
    [Decidable (B F F = 0)] :
    (Matrix.of fun i j => (u i ⬝ᵥ u j) ^ 3).rank = if B F F = 0 then 8 else 9 := by
  have hv : Submodule.span K (Set.range v) = B.orthogonal (K ∙ F) := by
    rw [← huniq, BilinForm.orthogonal_orthogonal hn hs.isRefl]
  simpa only [heval] using twelve_axis_rank B hs hn hdim F hF v hv

end Redundant

section Legendre

variable [CharZero K]

/-- The degree-three Legendre polynomial evaluated at an axis pairing. -/
def legendreThree (x : K) : K := (5 * x ^ 3 - 3 * x) / 2

/-- At the icosahedral angle, the degree-three kernel changes the sign. -/
theorem legendre_three_axis (x : K) (h : x ^ 2 = 1 / 5) : legendreThree x = -x := by
  unfold legendreThree
  linear_combination 5 * x / 2 * h

/-- The three off-diagonal dot products may have either sign. No choice
of square root of five is needed to verify that the determinant is nonzero. -/
theorem three_axis_det (x y z : K) (hx : x ^ 2 = 1 / 5) (hy : y ^ 2 = 1 / 5)
    (hz : z ^ 2 = 1 / 5) :
    let M := !![1, legendreThree x, legendreThree y;
      legendreThree x, 1, legendreThree z; legendreThree y, legendreThree z, 1]
    M.det = 2 / 5 - 2 * x * y * z ∧ M.det ≠ 0 := by
  intro M
  have hd : M.det = 2 / 5 - 2 * x * y * z := by
    simp [M, Matrix.det_fin_three, legendre_three_axis x hx, legendre_three_axis y hy,
      legendre_three_axis z hz]
    linear_combination -hx - hy - hz
  refine ⟨hd, ?_⟩
  rw [hd]
  intro h
  have hp : x * y * z = 1 / 5 := by linear_combination -h / 2
  have he := congrArg (fun t : K => t ^ 2) hp
  dsimp at he
  rw [mul_pow, mul_pow, hx, hy, hz] at he
  norm_num at he

/-- The determinant of the six pairings, over their common field. -/
noncomputable def axisDet {K : Type*} [Field K] (A : Matrix (Fin 6) (Fin 6) K) := A.det

/-- The six-axis test. The hypotheses on the six evaluation vectors are the
harmonic projection formula on unit axes and the uniqueness of their common
orthogonal cubic. In particular a basis of the hyperplane is deduced. -/
theorem six_axis_det_iff_null [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hdim : finrank K V = 7) (F : V) (hF : F ≠ 0) (v : Fin 6 → V)
    (u : Fin 6 → Fin 3 → K)
    (heval : ∀ i j, B (v i) (v j) = (u i ⬝ᵥ u j) ^ 3 - 3 / 5 * (u i ⬝ᵥ u j))
    (huniq : B.orthogonal (Submodule.span K (Set.range v)) = K ∙ F)
    (A : Matrix (Fin 6) (Fin 6) K)
    (he : ∀ i j, A i j = legendreThree (u i ⬝ᵥ u j)) :
    axisDet A = 0 ↔ B F F = 0 := by
  unfold axisDet
  let W := B.orthogonal (K ∙ F)
  have hv : Submodule.span K (Set.range v) = W := by
    unfold W
    rw [← huniq, BilinForm.orthogonal_orthogonal hn hs.isRefl]
  let w : Fin 6 → W := fun i =>
    ⟨v i, hv ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  have hspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    rw [← Submodule.map_le_map_iff_of_injective W.subtype_injective, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    exact hv.ge
  have hcard : Fintype.card (Fin 6) = finrank K W := by
    rw [Fintype.card_fin, BilinForm.finrank_orthogonal hn hs.isRefl, hdim,
      finrank_span_singleton hF]
  have hg := gram_det_zero_iff_null B hs hn F hF
    (basisOfTopLeSpanOfCardEqFinrank w hspan hcard)
  simp only [coe_basisOfTopLeSpanOfCardEqFinrank, show ∀ i, (w i : V) = v i from fun _ => rfl] at hg
  have hmat : A =
      (5 / 2 : K) • (Matrix.of fun i j => B (v i) (v j)) := by
    ext i j
    rw [he, Matrix.smul_apply, Matrix.of_apply, heval, smul_eq_mul]
    unfold legendreThree
    ring
  have hnz := pow_ne_zero (Fintype.card (Fin 6)) (show (5 / 2 : K) ≠ 0 by norm_num)
  simp only [hmat, Matrix.det_smul, mul_eq_zero, or_iff_right hnz]
  exact hg

end Legendre

section Schur

variable [CharZero K]

/-- In the projective space `Σ Xᵢ = 0`, the plane with normal `c` is the
polar plane of some point of the Schur quadric. -/
def SchurTangent (c : Fin 5 → K) : Prop :=
  ∃ x : Fin 5 → K, x ≠ 0 ∧ ∑ i, x i = 0 ∧ x ⬝ᵥ x = 0 ∧
    ∀ z : Fin 5 → K, ∑ i, z i = 0 → (c ⬝ᵥ z = 0 ↔ x ⬝ᵥ z = 0)

private theorem eq_zero_of_orthogonal_sum_zero (x : Fin 5 → K) (hx : ∑ i, x i = 0)
    (h : ∀ z : Fin 5 → K, ∑ i, z i = 0 → x ⬝ᵥ z = 0) : x = 0 := by
  have hc : ∀ i, x i = x 0 := by
    intro i
    have hz := h (Pi.single i 1 - Pi.single 0 1) (by
      simp [Finset.sum_sub_distrib, Pi.single_apply])
    rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one] at hz
    exact sub_eq_zero.mp hz
  have hsum : (5 : K) * x 0 = 0 := by
    simpa [hc] using hx
  have hzero := (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  exact funext fun i => (hc i).trans hzero

/-- Equality of projective planes is tested on the sum-zero subspace.
The converse uses that the dot product on this subspace is nondegenerate. -/
theorem schur_tangent_iff (c : Fin 5 → K) (hc : ∑ i, c i = 0) (hne : c ≠ 0) :
    SchurTangent c ↔ c ⬝ᵥ c = 0 := by
  constructor
  · rintro ⟨x, hx, hxsum, hxq, hplanes⟩
    have hxc : x ⬝ᵥ c = 0 := (dotProduct_comm x c).trans ((hplanes x hxsum).mpr hxq)
    by_contra hcc
    apply hx
    apply eq_zero_of_orthogonal_sum_zero x hxsum
    intro z hz
    let y := (c ⬝ᵥ c) • z - (c ⬝ᵥ z) • c
    have hy : ∑ i, y i = 0 := by
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hc, hz, mul_zero, sub_zero]
    have hcy : c ⬝ᵥ y = 0 := by
      simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have hxy := (hplanes y hy).mp hcy
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxc, mul_zero, sub_zero] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left hcc
  · exact fun h => ⟨c, hne, hc, h, fun _ _ => Iff.rfl⟩

/-- The diagonal entry is the squared tensor norm of xyz. Double transitivity
makes the other entries equal. The sole relation determines their value. -/
theorem gram_off_diagonal (B : LinearMap.BilinForm K V) (q : Fin 5 → V) (hrel : ∑ i, q i = 0)
    (hdiag : ∀ i, B (q i) (q i) = 1 / 6) (d : K)
    (hoff : ∀ i j, i ≠ j → B (q i) (q j) = d) : d = -(1 / 24) := by
  have hr : ∑ j, B (q 0) (q j) = 0 := by rw [← map_sum, hrel, map_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, hdiag,
    hoff _ _ (Ne.symm (Fin.succ_ne_zero _))] at hr
  linear_combination hr / 4

/-- Pairing with the five cubics recovers all five coefficients. -/
theorem five_cubic_row (B : LinearMap.BilinForm K V) (q : Fin 5 → V) (hrel : ∑ i, q i = 0)
    (hdiag : ∀ i, B (q i) (q i) = 1 / 6) (d : K)
    (hoff : ∀ i j, i ≠ j → B (q i) (q j) = d) (c : Fin 5 → K) (hc : ∑ i, c i = 0) (i : Fin 5) :
    B (q i) (∑ j, c j • q j) = 5 / 24 * c i := by
  have hd := gram_off_diagonal B q hrel hdiag d hoff
  have he (j : Fin 5) : B (q i) (c j • q j) =
      (if i = j then 5 / 24 * c j else 0) + d * c j := by
    rw [map_smul, smul_eq_mul]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, hdiag, hd]
      ring
    · rw [if_neg h, hoff i j h]
      ring
  rw [map_sum]
  simp_rw [he]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hc]

/-- The metric on the four-dimensional space of coefficients. -/
theorem five_cubic_norm (B : LinearMap.BilinForm K V) (q : Fin 5 → V) (hrel : ∑ i, q i = 0)
    (hdiag : ∀ i, B (q i) (q i) = 1 / 6) (d : K)
    (hoff : ∀ i j, i ≠ j → B (q i) (q j) = d) (c : Fin 5 → K) (hc : ∑ i, c i = 0) :
    B (∑ i, c i • q i) (∑ i, c i • q i) = 5 / 24 * (c ⬝ᵥ c) := by
  rw [BilinForm.sum_left, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [BilinForm.smul_left, five_cubic_row B q hrel hdiag d hoff c hc]
  ring

/-- Under Hitchin's Gram and relation hypotheses, nullity of the common
cubic is equivalent to tangency of its coefficient plane. -/
theorem five_cubic_tangency (B : LinearMap.BilinForm K V) (q : Fin 5 → V) (hrel : ∑ i, q i = 0)
    (hdiag : ∀ i, B (q i) (q i) = 1 / 6) (d : K)
    (hoff : ∀ i j, i ≠ j → B (q i) (q j) = d)
    (c : Fin 5 → K) (hc : ∑ i, c i = 0) (hne : c ≠ 0) :
    B (∑ i, c i • q i) (∑ i, c i • q i) = 0 ↔ SchurTangent c := by
  rw [five_cubic_norm B q hrel hdiag d hoff c hc, schur_tangent_iff c hc hne]
  exact mul_eq_zero.trans (or_iff_right (by norm_num))

/-- A unique normal in sum-zero coordinates determines the whole span,
even when some of the six projective points coincide. -/
theorem six_point_plane (p : Fin 6 → Fin 5 → K) (hp : ∀ i, ∑ j, p i j = 0)
    (c : Fin 5 → K) (hplanes : ∀ i, c ⬝ᵥ p i = 0)
    (hunique : ∀ d : Fin 5 → K, ∑ j, d j = 0 → (∀ i, d ⬝ᵥ p i = 0) → ∃ t : K, d = t • c)
    (z : Fin 5 → K) :
    z ∈ Submodule.span K (Set.range p) ↔ ∑ i, z i = 0 ∧ c ⬝ᵥ z = 0 := by
  let B : LinearMap.BilinForm K (Fin 5 → K) := dotProductBilin K K
  have hn : B.Nondegenerate := fun x => dotProduct_eq_zero x
  have hs : B.IsSymm := ⟨dotProduct_comm⟩
  let W := Submodule.span K (Set.range p)
  have he (d : Fin 5 → K) : d ∈ B.orthogonal W ↔ ∀ i, d ⬝ᵥ p i = 0 := by
    constructor
    · exact fun h i => hs.isRefl _ _ (h (p i) (Submodule.subset_span (Set.mem_range_self i)))
    · intro h
      have hw : W ≤ LinearMap.ker (B d) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact h i
      exact fun _ hy => hs.isRefl _ _ (LinearMap.mem_ker.mp (hw hy))
  change z ∈ W ↔ _
  rw [← BilinForm.orthogonal_orthogonal hn hs.isRefl W]
  constructor
  · intro h
    rw [← one_dotProduct]
    exact ⟨h 1 ((he 1).mpr fun i => (one_dotProduct _).trans (hp i)),
      h c ((he c).mpr hplanes)⟩
  · rintro ⟨hz, hcz⟩ x hx
    let a := (∑ i, x i) / 5
    have hm : ∑ i, (x - a • (1 : Fin 5 → K)) i = 0 := by
      simp [Finset.sum_sub_distrib, a]
      ring
    obtain ⟨t, ht⟩ := hunique (x - a • 1) hm (fun i => by
      rw [sub_dotProduct, smul_dotProduct, one_dotProduct, hp, (he x).mp hx i,
        smul_zero, sub_zero])
    have hd := congrArg (fun y => y ⬝ᵥ z) ht
    simpa only [sub_dotProduct, smul_dotProduct, one_dotProduct, hz, hcz, smul_zero, sub_zero]
      using hd

/-- Apply the plane calculation to the six evaluation maps on the space of
cubics. The geometric input is uniqueness up to scale of the common cubic.
The conclusion speaks directly about the span of the six images. -/
theorem common_cubic_tangency (B : LinearMap.BilinForm K V) (q : Fin 5 → V)
    (hrel : ∑ i, q i = 0) (hdiag : ∀ i, B (q i) (q i) = 1 / 6) (d : K)
    (hoff : ∀ i j, i ≠ j → B (q i) (q j) = d)
    (c : Fin 5 → K) (hc : ∑ i, c i = 0) (F : V) (hF : F = ∑ i, c i • q i)
    (hne : F ≠ 0) (L : Fin 6 → V →ₗ[K] K) (hvan : ∀ i, L i F = 0)
    (huniq : ∀ G ∈ Submodule.span K (Set.range q), (∀ i, L i G = 0) → ∃ t : K, G = t • F) :
    B F F = 0 ↔
      ∃ x : Fin 5 → K, x ≠ 0 ∧ ∑ i, x i = 0 ∧ x ⬝ᵥ x = 0 ∧
        ∀ z, z ∈ Submodule.span K (Set.range (fun i j => L i (q j))) ↔
          ∑ i, z i = 0 ∧ x ⬝ᵥ z = 0 := by
  let p : Fin 6 → Fin 5 → K := fun i j => L i (q j)
  have hp (i : Fin 6) : ∑ j, p i j = 0 := by
    simp only [p, ← map_sum, hrel, map_zero]
  have heval (b : Fin 5 → K) (i : Fin 6) :
      b ⬝ᵥ p i = L i (∑ j, b j • q j) := by simp [dotProduct, p, map_sum]
  have hplanes (i : Fin 6) : c ⬝ᵥ p i = 0 := by rw [heval, ← hF, hvan]
  have hu (b : Fin 5 → K) (hb : ∑ j, b j = 0) (hv : ∀ i, b ⬝ᵥ p i = 0) :
      ∃ t : K, b = t • c := by
    obtain ⟨t, ht⟩ := huniq (∑ j, b j • q j)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j)))
      (fun i => (heval b i).symm.trans (hv i))
    refine ⟨t, ?_⟩
    funext j
    have h := congrArg (B (q j)) ht
    rw [hF, map_smul, smul_eq_mul, five_cubic_row B q hrel hdiag d hoff b hb,
      five_cubic_row B q hrel hdiag d hoff c hc, mul_left_comm] at h
    exact mul_left_cancel₀ (by norm_num : (5 / 24 : K) ≠ 0) h
  have hplane := six_point_plane p hp c hplanes hu
  have hcne : c ≠ 0 := by
    intro h
    apply hne
    simp [hF, h]
  rw [hF, five_cubic_tangency B q hrel hdiag d hoff c hc hcne]
  constructor
  · rintro ⟨x, hx, hsum, hq, ht⟩
    refine ⟨x, hx, hsum, hq, fun z => (hplane z).trans ?_⟩
    exact and_congr_right (ht z)
  · rintro ⟨x, hx, hsum, hq, ht⟩
    refine ⟨x, hx, hsum, hq, ?_⟩
    intro z hz
    exact ⟨fun h => ((ht z).mp ((hplane z).mpr ⟨hz, h⟩)).2,
      fun h => ((hplane z).mp ((ht z).mpr ⟨hz, h⟩)).2⟩

end Schur
end TwoIcosahedra

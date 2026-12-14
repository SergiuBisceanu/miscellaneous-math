import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# The norm of the common cubic

Take polynomial coordinates on matrix space and use the ideal `I` of
functions vanishing at the identity. The three pairs of columns agree modulo
`I`. Alternation puts the exterior product in its third power,
and the bilinear pairing puts its norm in the sixth. The degree-24
invariant basis then determines the norm up to a nonzero scalar.

The calculation uses all local coordinates at once and requires no test
line through the identity. A separate argument with the action of the
alternating group on the factors gives conditional irreducibility.
-/

namespace TwoIcosahedra

section Cancellation

variable {R : Type*} [CommRing R] {M V : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

private lemma expand_column (F : M [⋀^Fin 6]→ₗ[R] V)
    (v : Fin 6 → M) (i : Fin 6) (a : R) (u : Fin 7 → M) (w : Fin 7 → R)
    (h : v i = ∑ j, w j • u j) (S : Submodule R V)
    (terms : ∀ j, (a * w j) • F (Function.update v i (u j)) ∈ S) :
    a • F v ∈ S := by
  have hexp : F v = F (Function.update v i (∑ j, w j • u j)) := by
    rw [← h, Function.update_eq_self]
  rw [hexp, F.map_update_sum, Finset.smul_sum]
  refine S.sum_mem fun j _ ↦ ?_
  rw [F.map_update_smul, smul_smul]
  exact terms j

/-- At a rank-one matrix choose the two local frames in which the map on
sextics has weights `1, D,…, D⁶`. Only triples of distinct weights contribute
to the alternating map, so the resulting vector is a multiple of `D³`. -/
theorem cancel_determinant_cube (F : M [⋀^Fin 6]→ₗ[R] V)
    (v : Fin 6 → M) (D : R) (u : Fin 7 → M) (a b c : Fin 7 → R)
    (h₁ : v 3 = ∑ i, (D ^ i.val * a i) • u i)
    (h₂ : v 4 = ∑ i, (D ^ i.val * b i) • u i)
    (h₃ : v 5 = ∑ i, (D ^ i.val * c i) • u i) :
    ∃ C, F v = D ^ 3 • C := by
  suffices hh : F v ∈ (Ideal.span {D ^ 3} • ⊤ : Submodule R V) by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hh
    obtain ⟨C, _, hC⟩ := hh
    exact ⟨C, hC.symm⟩
  rw [← one_smul R (F v)]
  refine expand_column F v 3 1 u (fun i ↦ D ^ i.val * a i) h₁ _ fun i ↦ ?_
  refine expand_column F _ 4 _ u (fun j ↦ D ^ j.val * b j) ?_ _ fun j ↦ ?_
  · simpa [Function.update_of_ne] using h₂
  refine expand_column F _ 5 _ u (fun k ↦ D ^ k.val * c k) ?_ _ fun k ↦ ?_
  · simpa [Function.update_of_ne] using h₃
  let m := Function.update (Function.update (Function.update v 3 (u i)) 4 (u j)) 5 (u k)
  by_cases hij : i = j
  · have h := F.map_eq_zero_of_eq m (i := 3) (j := 4)
      (by simp [m, Function.update_of_ne, hij]) (by decide)
    rw [h, smul_zero]
    exact zero_mem _
  by_cases hik : i = k
  · have h := F.map_eq_zero_of_eq m (i := 3) (j := 5)
      (by simp [m, Function.update_of_ne, hik]) (by decide)
    rw [h, smul_zero]
    exact zero_mem _
  by_cases hjk : j = k
  · have h := F.map_eq_zero_of_eq m (i := 4) (j := 5)
      (by simp [m, Function.update_of_ne, hjk]) (by decide)
    rw [h, smul_zero]
    exact zero_mem _
  have low : 3 ≤ i.val + j.val + k.val := by omega
  refine Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr ?_) Submodule.mem_top
  rw [one_mul, mul_mul_mul_comm (D ^ i.val) (a i), mul_mul_mul_comm (D ^ i.val * D ^ j.val),
    ← pow_add, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow D low) _

end Cancellation

section Vanishing

variable {R : Type*} [CommRing R] {I : Ideal R} {D : R}
variable {M V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

private lemma pow_sub_one_mem (hD : D - 1 ∈ I) (k : ℕ) : D ^ k - 1 ∈ I := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← sub_add_sub_cancel (D ^ k * D) D 1, ← sub_one_mul]
    exact I.add_mem (I.mul_mem_right _ ih) hD

/-- A factor equal to one at the identity does not affect the order of vanishing. -/
theorem cancel_identity_factor (hD : D - 1 ∈ I) (k n : ℕ) {x : R}
    (h : D ^ k * x ∈ I ^ n) : x ∈ I ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    have hx := ih (Ideal.pow_le_pow_right n.le_succ h)
    have hdiff : D ^ k * x - x ∈ I ^ (n + 1) := by
      rw [← sub_one_mul, pow_succ']
      exact Ideal.mul_mem_mul (pow_sub_one_mem hD k) hx
    simpa using (I ^ (n + 1)).sub_mem h hdiff

private lemma subtract_column (F : M [⋀^Fin 6]→ₗ[R] V)
    (v : Fin 6 → M) {i j : Fin 6} (hne : i ≠ j) (n : ℕ)
    (h : v i - v j ∈ (I • ⊤ : Submodule R M))
    (other : ∀ x, F (Function.update v i x) ∈ (I ^ n • ⊤ : Submodule R V)) :
    F v ∈ (I ^ (n + 1) • ⊤ : Submodule R V) := by
  have heq : F v = F (Function.update v i (v i - v j)) := by
    rw [F.map_update_sub, Function.update_eq_self, F.map_update_self _ hne, sub_zero]
  rw [heq, pow_succ', Submodule.mul_smul]
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr x _
    rw [F.map_update_smul]
    exact Submodule.smul_mem_smul hr (other x)
  · intro x y hx hy
    rw [F.map_update_add]
    exact add_mem hx hy

/-- Three moving columns specialise to the three fixed columns.
The alternating map may include Hodge duality. -/
theorem three_columns (F : M [⋀^Fin 6]→ₗ[R] V) (v : Fin 6 → M)
    (h₁ : v 3 - v 0 ∈ (I • ⊤ : Submodule R M))
    (h₂ : v 4 - v 1 ∈ (I • ⊤ : Submodule R M))
    (h₃ : v 5 - v 2 ∈ (I • ⊤ : Submodule R M)) :
    F v ∈ (I ^ 3 • ⊤ : Submodule R V) := by
  refine subtract_column F v (by decide : (3 : Fin 6) ≠ 0) 2 h₁ fun x ↦ ?_
  refine subtract_column F _ (by decide : (4 : Fin 6) ≠ 1) 1 ?_ fun y ↦ ?_
  · simpa [Function.update_of_ne] using h₂
  refine subtract_column F _ (by decide : (5 : Fin 6) ≠ 2) 0 ?_ fun z ↦ ?_
  · simpa [Function.update_of_ne] using h₃
  · rw [pow_zero, Submodule.one_smul]
    exact Submodule.mem_top

private lemma pairing_mem (B : V →ₗ[R] V →ₗ[R] R) {J : Ideal R} {x y : V}
    (hx : x ∈ (J • ⊤ : Submodule R V)) (hy : y ∈ (J • ⊤ : Submodule R V)) :
    B x y ∈ J * J := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr a _
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro s hs b _
      rw [map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      exact Ideal.mul_mem_mul hr (J.mul_mem_right _ hs)
    · intro b c hb hc
      rw [map_add]
      exact add_mem hb hc
  · intro a b ha hb
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb

/-- With the polynomial normal `C` of the note, the unnormalised exterior
product is `D³ • C`. The squared norm therefore vanishes to order at least six. -/
theorem norm_order_six (F : M [⋀^Fin 6]→ₗ[R] V) (v : Fin 6 → M)
    (B : V →ₗ[R] V →ₗ[R] R) (C : V) (hD : D - 1 ∈ I)
    (h₁ : v 3 - v 0 ∈ (I • ⊤ : Submodule R M))
    (h₂ : v 4 - v 1 ∈ (I • ⊤ : Submodule R M))
    (h₃ : v 5 - v 2 ∈ (I • ⊤ : Submodule R M))
    (hC : F v = D ^ 3 • C) : B C C ∈ I ^ 6 := by
  have h := three_columns F v h₁ h₂ h₃
  have hn := pairing_mem B h h
  rw [hC, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_add, ← pow_add] at hn
  exact cancel_identity_factor hD 6 6 hn

end Vanishing

section Reflection

open scoped Quaternion

variable {R : Type*} [CommRing R]

/-- Reflection in the hyperplane normal to a unit quaternion. The real
coordinate of `q * star a` is the bilinear scalar product of `q` and `a`. -/
theorem quaternion_reflection (q a : ℍ[R]) (ha : Quaternion.normSq a = 1) :
    q - (2 * (q * star a).re) • a = (-a) * star q * a := by
  have h := congrArg (fun z : ℍ[R] ↦ z * a) (Quaternion.self_add_star' (q * star a))
  dsimp only at h
  rw [add_mul, mul_assoc q, Quaternion.star_mul_self, ha, Quaternion.coe_one, mul_one,
    star_mul, star_star, Quaternion.coe_mul_eq_smul] at h
  rw [← h, ← sub_sub, sub_self, zero_sub, neg_mul, neg_mul]

/-- Left and right symmetry, together with conjugation symmetry, give
invariance under the corresponding reflection of the root system. -/
theorem reflection_invariance {Y : Type*} (N : ℍ[R] → Y) (a : ℍ[R])
    (ha : Quaternion.normSq a = 1) (left : ∀ q, N ((-a) * q) = N q)
    (right : ∀ q, N (q * a) = N q) (adj : ∀ q, N (star q) = N q) (q : ℍ[R]) :
    N (q - (2 * (q * star a).re) • a) = N q := by
  rw [quaternion_reflection q a ha, right, left, adj]

end Reflection

section Identification

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {I : Ideal R} {D f₁₂ f₂₀ f₂₄ N : R}

/-- Local orders in the degree-24 invariant basis of Calvo, Huizenga and
Szemberg, §5.2. The marked root is `(0, 0, 0, 1)` in their coordinates. -/
structure LeadingOrders (I : Ideal R) (D f₁₂ f₂₀ f₂₄ : R) : Prop where
  proper : I ≠ ⊤
  det : D - 1 ∈ I
  order₂ : f₁₂ ∈ I ^ 2
  exact₂ : f₁₂ ∉ I ^ 3
  order₄ : f₂₀ ∈ I ^ 4
  exact₄ : f₂₀ ∉ I ^ 5
  order₆ : f₂₄ ∈ I ^ 6
  exact₆ : f₂₄ ∉ I ^ 7

/-- Expansion of `N` in the four published forms. No uniqueness of
coefficients is assumed. -/
def Degree24Span (K : Type*) [Field K] [Algebra K R] (D f₁₂ f₂₀ f₂₄ N : R) : Prop :=
  ∃ a b c e : K, N = a • D ^ 12 +
    (b • (D ^ 6 * f₁₂) + (c • (D ^ 2 * f₂₀) + e • f₂₄))

/-- Weighted monomials of degree 24 in generators of degrees 2, 12, 20 and 30. -/
def InvariantDegree24 (K : Type*) [Field K] [Algebra K R] (D f₁₂ f₂₀ f₃₀ N : R) : Prop :=
  N ∈ Submodule.span K {x : R | ∃ i j k l : ℕ, 2 * i + 12 * j + 20 * k + 30 * l = 24 ∧
    x = D ^ i * f₁₂ ^ j * f₂₀ ^ k * f₃₀ ^ l}

/-- Enumerate the monomials in the invariant ring and replace the square
of the degree-12 generator using the published normalisation. -/
theorem degree24_span {f₃₀ : R} (h₂₄ : 3 * f₂₄ = D ^ 2 * f₂₀ - f₁₂ ^ 2)
    (hN : InvariantDegree24 K D f₁₂ f₂₀ f₃₀ N) : Degree24Span K D f₁₂ f₂₀ f₂₄ N := by
  unfold InvariantDegree24 at hN
  induction hN using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, k, l, hw, rfl⟩ := hx
    have choices :
        (i = 12 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 6 ∧ j = 1 ∧ k = 0 ∧ l = 0) ∨
        (i = 2 ∧ j = 0 ∧ k = 1 ∧ l = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 0) := by
      have hl : l = 0 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with h | h <;> omega
    rcases choices with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨1, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, by simp⟩
    · refine ⟨0, 0, 1, -3, ?_⟩
      simp only [pow_zero, one_mul, mul_one, zero_smul, zero_add, one_smul, neg_smul]
      rw [Algebra.smul_def, map_ofNat, h₂₄, ← sub_eq_add_neg, sub_sub_cancel]
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, c, e, rfl⟩ := hx
    obtain ⟨a', b', c', e', rfl⟩ := hy
    refine ⟨a + a', b + b', c + c', e + e', ?_⟩
    simp only [add_smul]
    ac_rfl
  | smul r x _ hx =>
    obtain ⟨a, b, c, e, rfl⟩ := hx
    exact ⟨r * a, r * b, r * c, r * e, by simp only [smul_add, smul_smul]⟩

private lemma leading_coeff_zero {x y : R} {a : K} {n k : ℕ}
    (hd : D - 1 ∈ I) (hlow : x ∉ I ^ n) (hhigh : y ∈ I ^ n)
    (hs : a • (D ^ k * x) + y ∈ I ^ n) : a = 0 := by
  by_contra ha
  have hc : a • (D ^ k * x) ∈ I ^ n := by
    simpa using (I ^ n).sub_mem hs hhigh
  have ht := Submodule.smul_of_tower_mem (I ^ n) a⁻¹ hc
  rw [inv_smul_smul₀ ha] at ht
  exact hlow (cancel_identity_factor hd k n ht)

/-- Successively read the orders zero, two and four. -/
theorem degree24_order_six_iff
    (H : LeadingOrders I D f₁₂ f₂₀ f₂₄)
    (basis : Degree24Span K D f₁₂ f₂₀ f₂₄ N) :
    N ∈ I ^ 6 ↔ ∃ e : K, N = e • f₂₄ := by
  constructor
  · intro hn
    obtain ⟨a, b, c, e, rfl⟩ := basis
    have he := Submodule.smul_of_tower_mem (I ^ 6) e H.order₆
    have hc : c • (D ^ 2 * f₂₀) + e • f₂₄ ∈ I ^ 4 :=
      add_mem (Submodule.smul_of_tower_mem _ c ((I ^ 4).mul_mem_left _ H.order₄))
        (Ideal.pow_le_pow_right (by decide : 4 ≤ 6) he)
    have hb : b • (D ^ 6 * f₁₂) + (c • (D ^ 2 * f₂₀) + e • f₂₄) ∈ I ^ 2 :=
      add_mem (Submodule.smul_of_tower_mem _ b ((I ^ 2).mul_mem_left _ H.order₂))
        (Ideal.pow_le_pow_right (by decide : 2 ≤ 4) hc)
    have ha₀ : a = 0 := by
      have h₀ : (1 : R) ∉ I ^ 1 := by
        rw [pow_one]
        exact fun h ↦ H.proper ((I.eq_top_iff_one).mpr h)
      apply leading_coeff_zero (k := 12) H.det h₀
        (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) hb)
      rw [mul_one]
      exact Ideal.pow_le_pow_right (by decide : 1 ≤ 6) hn
    rw [ha₀, zero_smul, zero_add] at hn
    have hb₀ : b = 0 := leading_coeff_zero H.det H.exact₂
      (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) hc)
      (Ideal.pow_le_pow_right (by decide : 3 ≤ 6) hn)
    rw [hb₀, zero_smul, zero_add] at hn
    have hc₀ : c = 0 := leading_coeff_zero H.det H.exact₄
      (Ideal.pow_le_pow_right (by decide : 5 ≤ 6) he)
      (Ideal.pow_le_pow_right (by decide : 5 ≤ 6) hn)
    exact ⟨e, by simp [ha₀, hb₀, hc₀]⟩
  · rintro ⟨e, rfl⟩
    exact Submodule.smul_of_tower_mem _ e H.order₆

/-- Identification of the norm and its exact multiplicity, conditional on
the invariant-ring expansion, the stated local orders and the exterior
product formula for the polynomial normal. -/
theorem invariant_norm {M V : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V]
    (F : M [⋀^Fin 6]→ₗ[R] V) (v : Fin 6 → M) (B : V →ₗ[R] V →ₗ[R] R) (C : V)
    (h₁ : v 3 - v 0 ∈ (I • ⊤ : Submodule R M))
    (h₂ : v 4 - v 1 ∈ (I • ⊤ : Submodule R M))
    (h₃ : v 5 - v 2 ∈ (I • ⊤ : Submodule R M))
    (hC : F v = D ^ 3 • C) (hN : B C C ≠ 0)
    (H : LeadingOrders I D f₁₂ f₂₀ f₂₄)
    (basis : Degree24Span K D f₁₂ f₂₀ f₂₄ (B C C)) :
    (∃ e : K, e ≠ 0 ∧ B C C = e • f₂₄) ∧ B C C ∈ I ^ 6 ∧ B C C ∉ I ^ 7 := by
  have h := norm_order_six F v B C H.det h₁ h₂ h₃ hC
  obtain ⟨e, he⟩ := (degree24_order_six_iff H basis).mp h
  have he₀ : e ≠ 0 := fun h₀ ↦ hN (by rw [he, h₀, zero_smul])
  refine ⟨⟨e, he₀, he⟩, h, fun h₇ ↦ H.exact₆ ?_⟩
  rw [he] at h₇
  simpa only [inv_smul_smul₀ he₀] using Submodule.smul_of_tower_mem (I ^ 7) e⁻¹ h₇

end Identification

section Factors

/-- At each projective root of the 600-cell take the unique factor
containing that point. The map is equivariant for left multiplication.
All sixty points must therefore select the same factor. -/
theorem one_factor_through_roots {ι : Type*} [Fintype ι]
    (deg : ι → ℕ) (hmin : ∀ i, 6 ≤ deg i) (hsum : ∑ i, deg i ≤ 24)
    (ρ : alternatingGroup (Fin 5) →* Equiv.Perm ι)
    (atRoot : alternatingGroup (Fin 5) → ι)
    (heq : ∀ g h, atRoot (g * h) = ρ g (atRoot h)) :
    ∀ g, atRoot g = atRoot 1 := by
  have bound : Nat.card ι ≤ 4 := by
    have h : ∑ _ : ι, 6 ≤ 24 := (Finset.sum_le_sum (fun i _ ↦ hmin i)).trans hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.card_eq_fintype_card]
    omega
  have hρ : ρ = 1 := by
    apply ρ.ker_eq_top_iff.mp
    rcases (MonoidHom.normal_ker ρ).eq_bot_or_eq_top with hker | hker
    · have h := Nat.card_le_card_of_injective ρ (ρ.ker_eq_bot_iff.mp hker)
      rw [nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at h
      exact False.elim ((by decide : ¬ Nat.factorial 5 / 2 ≤ Nat.factorial 4)
        (h.trans (Nat.factorial_le bound)))
    · exact hker
  intro g
  simpa [hρ] using heq g 1

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- On the reflecting hyperplane, `s G - G` vanishes. A semi-invariant
factor having no mirror as a component is therefore fixed. -/
theorem mirror_fixes_factor (s : R → R) (L G : R) (a : K)
    (h : s G = a • G) (hmirror : L ∣ s G - G) (hcomp : ¬ L ∣ G) :
    s G = G := by
  by_cases ha : a = 1
  · rw [h, ha, one_smul]
  exfalso
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)).map (algebraMap K R)
  apply hcomp
  apply hu.dvd_mul_left.mp
  rw [← Algebra.smul_def, sub_smul, one_smul, ← h]
  exact hmirror

/-- The factor data used in §9. The local input is a distinguished
irreducible factor of order six at each root. The left translations act
on their indices. Each reflection transports the distinguished factor
at the identity to one at a root, possibly rescaled. -/
structure RootFactors (K R ι S : Type*) [Field K] [CommRing R] [Algebra K R] [Fintype ι]
    (I : Ideal R) where
  factor : ι → R
  irreducible : ∀ i, Irreducible (factor i)
  degree : ι → ℕ
  minDegree : ∀ i, 6 ≤ degree i
  sumDegree : ∑ i, degree i ≤ 24
  leftAction : alternatingGroup (Fin 5) →* Equiv.Perm ι
  atRoot : alternatingGroup (Fin 5) → ι
  equivariant : ∀ g h, atRoot (g * h) = leftAction g (atRoot h)
  localOrder : factor (atRoot 1) ∈ I ^ 6
  reflection : S → R → R
  mirror : S → R
  restrict : ∀ s p, mirror s ∣ reflection s p - p
  noMirror : ∀ s i, ¬ mirror s ∣ factor i
  transport : ∀ s, ∃ (g : alternatingGroup (Fin 5)) (a : K),
    reflection s (factor (atRoot 1)) = a • factor (atRoot g)

variable {ι S : Type*} [Fintype ι] {I : Ideal R} {D f₁₂ f₂₀ f₂₄ : R}

/-- The factor through the identity is invariant under every reflection. -/
theorem RootFactors.fixed (P : RootFactors K R ι S I) (s : S) :
    P.reflection s (P.factor (P.atRoot 1)) = P.factor (P.atRoot 1) := by
  obtain ⟨g, a, hg⟩ := P.transport s
  rw [one_factor_through_roots P.degree P.minDegree P.sumDegree
    P.leftAction P.atRoot P.equivariant g] at hg
  exact mirror_fixes_factor _ _ _ a hg (P.restrict s _) (P.noMirror s _)

/-- The invariant ring supplies a degree-24 expansion for an invariant
factor after multiplication by a power of `D`. Uniqueness forces that
power to be zero, since `D` does not divide `f₂₄`. -/
theorem irreducible_degree24 [IsDomain R]
    (H : LeadingOrders I D f₁₂ f₂₀ f₂₄) (hD : ¬ D ∣ f₂₄)
    (P : RootFactors K R ι S I)
    (pad : ∀ i, (∀ s, P.reflection s (P.factor i) = P.factor i) →
      ∃ k : ℕ, Degree24Span K D f₁₂ f₂₀ f₂₄ (D ^ k * P.factor i)) :
    Irreducible f₂₄ := by
  obtain ⟨k, hk⟩ := pad (P.atRoot 1) P.fixed
  obtain ⟨a, ha⟩ := (degree24_order_six_iff H hk).mp
    ((I ^ 6).mul_mem_left _ P.localOrder)
  have hD₀ : D ≠ 0 := by
    intro h₀
    exact H.proper ((I.eq_top_iff_one).mpr (by simpa [h₀] using I.neg_mem H.det))
  have ha₀ : a ≠ 0 := by
    intro h₀
    rw [h₀, zero_smul] at ha
    exact (mul_ne_zero (pow_ne_zero _ hD₀) (P.irreducible _).ne_zero) ha
  have hu := (isUnit_iff_ne_zero.mpr ha₀).map (algebraMap K R)
  rw [Algebra.smul_def] at ha
  have hk₀ : k = 0 := by
    by_contra hpos
    apply hD
    apply hu.dvd_mul_left.mp
    rw [← ha]
    exact dvd_mul_of_dvd_left (dvd_pow_self D hpos) _
  rw [hk₀, pow_zero, one_mul] at ha
  rw [← irreducible_isUnit_mul hu, ← ha]
  exact P.irreducible _

/-- Combining the degree calculation with the local and factor arguments.
The hypotheses separate the two geometric inputs, the exterior-product
model and the factors through the projective roots, from the invariant
ring supplied by Calvo, Huizenga and Szemberg. -/
theorem norm_identification [IsDomain R] {f₃₀ : R}
    {M V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    (F : M [⋀^Fin 6]→ₗ[R] V) (v : Fin 6 → M) (B : V →ₗ[R] V →ₗ[R] R) (C : V)
    (h₁ : v 3 - v 0 ∈ (I • ⊤ : Submodule R M))
    (h₂ : v 4 - v 1 ∈ (I • ⊤ : Submodule R M))
    (h₃ : v 5 - v 2 ∈ (I • ⊤ : Submodule R M))
    (hC : F v = D ^ 3 • C) (hN : B C C ≠ 0)
    (H : LeadingOrders I D f₁₂ f₂₀ f₂₄) (hD : ¬ D ∣ f₂₄)
    (h₂₄ : 3 * f₂₄ = D ^ 2 * f₂₀ - f₁₂ ^ 2)
    (hinv : InvariantDegree24 K D f₁₂ f₂₀ f₃₀ (B C C))
    (P : RootFactors K R ι S I)
    (pad : ∀ i, (∀ s, P.reflection s (P.factor i) = P.factor i) →
      ∃ k : ℕ, InvariantDegree24 K D f₁₂ f₂₀ f₃₀ (D ^ k * P.factor i)) :
    (∃ e : K, e ≠ 0 ∧ B C C = e • f₂₄) ∧ B C C ∈ I ^ 6 ∧ B C C ∉ I ^ 7 ∧
      Irreducible (B C C) := by
  obtain ⟨⟨a, ha, heq⟩, h₆, h₇⟩ :=
    invariant_norm F v B C h₁ h₂ h₃ hC hN H (degree24_span h₂₄ hinv)
  refine ⟨⟨a, ha, heq⟩, h₆, h₇, ?_⟩
  have hu := (isUnit_iff_ne_zero.mpr ha).map (algebraMap K R)
  rw [heq, Algebra.smul_def, irreducible_isUnit_mul hu]
  apply irreducible_degree24 H hD P
  intro i hi
  obtain ⟨k, hk⟩ := pad i hi
  exact ⟨k, degree24_span h₂₄ hk⟩

end Factors

end TwoIcosahedra

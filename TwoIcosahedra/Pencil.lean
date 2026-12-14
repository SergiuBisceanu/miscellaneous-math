import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counting the parameters of an icosahedral pencil

Use orthonormal coordinates on the four-dimensional space of harmonic
cubics through the fixed axes. The moving conditions give three rows of
quartics. We start with those rows, prove the Gram determinant test for
incidence with the complex quadric, and count the parameters.

The construction of the rows, generic transversality, the avoidance of
excluded rotations and the comparison of the two determinants belong to
the geometric argument in the note.
-/

namespace TwoIcosahedra

open Matrix Polynomial

noncomputable section

/-- The three conditions on a null cubic have a nontrivial common solution.
The quadratic form is bilinear over the complex numbers. -/
def NullIncidence (B : Matrix (Fin 3) (Fin 4) ℂ) : Prop :=
  ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ B *ᵥ x = 0 ∧ x ⬝ᵥ x = 0

/-- Append a fourth row given by a nonzero vector in the kernel.
In the absence of a null solution the resulting map is surjective. -/
private theorem augmented_surjective {B : Matrix (Fin 3) (Fin 4) ℂ}
    (hn : ¬ NullIncidence B) {x : Fin 4 → ℂ} (hx : x ≠ 0) (hBx : B *ᵥ x = 0) :
    Function.Surjective (fun v => (B *ᵥ v, x ⬝ᵥ v)) := by
  let L : (Fin 4 → ℂ) →ₗ[ℂ] ((Fin 3 → ℂ) × ℂ) :=
    { toFun := fun v => (B *ᵥ v, x ⬝ᵥ v)
      map_add' := by intros; simp [mulVec_add, dotProduct_add]
      map_smul' := by intros; simp [mulVec_smul, dotProduct_smul] }
  change Function.Surjective L
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Module.finrank_prod]), ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro v hv
  have hBv : B *ᵥ v = 0 := congrArg Prod.fst hv
  have hxv : x ⬝ᵥ v = 0 := congrArg Prod.snd hv
  have hxx : x ⬝ᵥ x ≠ 0 := fun h => hn ⟨x, hx, hBx, h⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(v ⬝ᵥ v) / (x ⬝ᵥ x)) (by decide : 0 < 2)
  have he : v + c • x = 0 := by
    by_contra h
    apply hn
    refine ⟨_, h, by simp [mulVec_add, mulVec_smul, hBv, hBx], ?_⟩
    rw [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_comm v x, hxv]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, ← mul_assoc, ← sq,
      hc, div_mul_cancel₀ _ hxx, add_neg_cancel]
  have hc0 := congrArg (fun z => x ⬝ᵥ z) he
  simp [dotProduct_add, hxv, dotProduct_smul, hxx] at hc0
  simpa [hc0] using he

/-- In dimension four, three linear conditions meet the null quadric
precisely when their Gram determinant vanishes. No rank hypothesis is needed. -/
theorem gram_incidence (B : Matrix (Fin 3) (Fin 4) ℂ) :
    (B * Bᵀ).det = 0 ↔ NullIncidence B := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := exists_mulVec_eq_zero_iff.mpr h
    rw [← mulVec_mulVec] at he
    by_contra hn
    have hz : Bᵀ *ᵥ y = 0 := by
      by_contra hnz
      apply hn
      refine ⟨_, hnz, he, ?_⟩
      rw [dotProduct_mulVec, vecMul_transpose, he, zero_dotProduct]
    have hninj : ¬ Function.Injective B.mulVecLin := by
      intro hi
      have := LinearMap.finrank_le_finrank_of_injective hi
      simp at this
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hninj
    push_neg at hninj
    obtain ⟨x, hBx, hx⟩ := hninj
    apply hy
    apply dotProduct_eq_zero
    intro w
    obtain ⟨v, hv⟩ := augmented_surjective hn hx hBx (w, 0)
    have hBw : B *ᵥ v = w := congrArg Prod.fst hv
    rw [← hBw, dotProduct_mulVec, ← mulVec_transpose, hz, zero_dotProduct]
  · rintro ⟨x, hx, hBx, hxx⟩
    by_contra hd
    let L : ((Fin 3 → ℂ) × ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun p => Bᵀ *ᵥ p.1 + p.2 • x
        map_add' := by intros; simp [mulVec_add, add_smul, add_add_add_comm]
        map_smul' := by intros; simp [mulVec_smul, smul_add, smul_smul] }
    have hs : Function.Surjective L := by
      rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [Module.finrank_prod]), ← LinearMap.ker_eq_bot,
        LinearMap.ker_eq_bot']
      rintro ⟨y, c⟩ (he : Bᵀ *ᵥ y + c • x = 0)
      have := congrArg B.mulVec he
      simp only [mulVec_add, mulVec_mulVec, mulVec_smul, hBx, smul_zero, add_zero,
        mulVec_zero] at this
      have hy := eq_zero_of_mulVec_eq_zero hd this
      subst y
      simp [hx] at he
      simp [he]
    apply hx
    apply dotProduct_eq_zero
    intro w
    obtain ⟨⟨y, c⟩, rfl⟩ := hs w
    change x ⬝ᵥ (Bᵀ *ᵥ y + c • x) = 0
    rw [dotProduct_add, dotProduct_mulVec, vecMul_transpose, hBx,
      zero_dotProduct, dotProduct_smul, hxx, smul_zero, add_zero]

/-- Rows of the pencil in an orthonormal basis of the four-space. -/
abbrev Rows := Matrix (Fin 3) (Fin 4) ℂ[X]

/-- Polynomial cutting out the null parameters. -/
def incidencePolynomial (A : Rows) : ℂ[X] := (A * Aᵀ).det

/-- Substitution in all three equations. -/
def specialize (A : Rows) (z : ℂ) := A.map (evalRingHom z)

/-- The coefficient of order d in each matrix entry. -/
def layer (A : Rows) (d : ℕ) := A.map (fun p => p.coeff d)

theorem eval_incidencePolynomial (A : Rows) (z : ℂ) :
    (incidencePolynomial A).eval z = (specialize A z * (specialize A z)ᵀ).det := by
  change evalRingHom z (A * Aᵀ).det = _
  rw [RingHom.map_det]
  change ((A * Aᵀ).map (evalRingHom z)).det = _
  rw [Matrix.map_mul]
  rfl

theorem incidencePolynomial_zero_iff (A : Rows) (z : ℂ) :
    (incidencePolynomial A).eval z = 0 ↔ NullIncidence (specialize A z) := by
  rw [eval_incidencePolynomial, gram_incidence]

private theorem det_bound {G : Matrix (Fin 3) (Fin 3) ℂ[X]} {n : ℕ}
    (h : ∀ i j, (G i j).natDegree ≤ n) :
    G.det.natDegree ≤ 3 * n ∧
    G.det.coeff (3 * n) = (G.map (fun p => p.coeff n)).det := by
  constructor
  · rw [det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    have hb : (∏ i, G (σ i) i).natDegree ≤ 3 * n := by
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 3, n := Finset.sum_le_sum (fun i _ => h (σ i) i)
        _ = 3 * n := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, natDegree_neg]
  · rw [det_apply, finset_sum_coeff, det_apply]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [coeff_smul]
    have ht := coeff_prod_of_natDegree_le Finset.univ (fun i => G (σ i) i) n
      (fun i _ => h (σ i) i)
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    rw [ht]
    rfl

/-- If the leading equations miss the quadric, their Gram determinant has
degree six times the row degree. In particular a quartic frame gives 24. -/
theorem incidencePolynomial_degree {A : Rows} {d : ℕ}
    (hb : ∀ i j, (A i j).natDegree ≤ d) (ht : ¬ NullIncidence (layer A d)) :
    (incidencePolynomial A).natDegree = 6 * d := by
  have hg : ∀ i j, ((A * Aᵀ) i j).natDegree ≤ d + d := by
    intro i j
    rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _
      (fun k _ => natDegree_mul_le.trans (Nat.add_le_add (hb i k) (hb j k)))
  have he : (A * Aᵀ).map (fun p => p.coeff (d + d)) = layer A d * (layer A d)ᵀ := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply, finset_sum_coeff, Matrix.mul_apply]
    exact Finset.sum_congr rfl
      (fun k _ => coeff_mul_add_eq_of_natDegree_le (hb i k) (hb j k))
  obtain ⟨hl, hc⟩ := det_bound hg
  rw [show 6 * d = 3 * (d + d) by omega]
  apply natDegree_eq_of_le_of_coeff_ne_zero hl
  rw [hc, he, Ne, gram_incidence]
  exact ht

/-- The residual rows when the pencil runs through the identity. -/
def residual (A : Rows) : Rows := A.map divX

/-- Dividing each of three equations by the parameter extracts a sixth
power from the Gram determinant. -/
theorem incidencePolynomial_factor {A : Rows} (h0 : layer A 0 = 0) :
    incidencePolynomial A = X ^ 6 * incidencePolynomial (residual A) := by
  have he : A = (X : ℂ[X]) • residual A := by
    apply Matrix.ext; intro i j
    have hz : (A i j).coeff 0 = 0 := congrArg (fun M => M i j) h0
    simpa [hz] using (X_mul_divX_add (A i j)).symm
  calc
    incidencePolynomial A = incidencePolynomial ((X : ℂ[X]) • residual A) :=
      congrArg incidencePolynomial he
    _ = _ := by
      unfold incidencePolynomial
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, det_smul]
      simp only [Fintype.card_fin, ← sq, ← pow_mul]

theorem residual_nonzero {A : Rows} (ht : ¬ NullIncidence (layer A 1)) :
    (incidencePolynomial (residual A)).eval 0 ≠ 0 := by
  have he : specialize (residual A) 0 = layer A 1 := by
    ext i j
    change eval 0 (divX (A i j)) = _
    rw [← coeff_zero_eq_eval_zero, coeff_divX]
    rfl
  rwa [Ne, incidencePolynomial_zero_iff, he]

theorem incidencePolynomial_multiplicity {A : Rows}
    (h0 : layer A 0 = 0) (ht : ¬ NullIncidence (layer A 1)) :
    rootMultiplicity 0 (incidencePolynomial A) = 6 := by
  have he := residual_nonzero ht
  have hne : incidencePolynomial (residual A) ≠ 0 := fun h => he (by simp [h])
  have hm := rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 6) hne
  rw [incidencePolynomial_factor h0, mul_comm]
  simpa only [map_zero, sub_zero, rootMultiplicity_eq_zero (x := 0)
    (p := incidencePolynomial (residual A)) he, zero_add] using hm

/-- Distinct complex parameters. The zero polynomial is excluded by the
separability hypothesis in the counting statements. -/
def parameters (A : Rows) : Finset ℂ := (incidencePolynomial A).roots.toFinset

theorem mem_parameters {A : Rows} (h : (incidencePolynomial A).Separable) (z : ℂ) :
    z ∈ parameters A ↔ NullIncidence (specialize A z) := by
  rw [parameters, Multiset.mem_toFinset, mem_roots h.ne_zero,
    IsRoot.def, incidencePolynomial_zero_iff]

/-- Every solution is counted once for a separable determinant. -/
theorem parameter_count {A : Rows} {d : ℕ} (hb : ∀ i j, (A i j).natDegree ≤ d)
    (ht : ¬ NullIncidence (layer A d)) (hs : (incidencePolynomial A).Separable) :
    (parameters A).card = 6 * d := by
  have he := natDegree_eq_card_roots (IsAlgClosed.splits (incidencePolynomial A))
  rw [Polynomial.map_id] at he
  rw [parameters, Multiset.toFinset_card_of_nodup (nodup_roots hs), ← he,
    incidencePolynomial_degree hb ht]

/-- The parameter count equals the intersection number computed by the
relations a² = h³ = 0 and ∫ a h² = 2 on the product of a line and a quadric.
Only these three inputs from the Chow ring are required. -/
theorem parameter_integral {A : Rows} {d : ℕ} (hb : ∀ i j, (A i j).natDegree ≤ d)
    (ht : ¬ NullIncidence (layer A d)) (hs : (incidencePolynomial A).Separable)
    {R : Type*} [CommRing R] (a h : R) (ha : a ^ 2 = 0) (hh : h ^ 3 = 0)
    (degree : R →+ ℤ) (hq : degree (a * h ^ 2) = 2) :
    degree ((d • a + h) ^ 3) = (parameters A).card := by
  have he : (d • a + h) ^ 3 = (3 * d) • (a * h ^ 2) := by
    calc
      _ = (3 * d) • (a * h ^ 2) + a ^ 2 * ((d : R) ^ 3 * a + 3 * d ^ 2 * h) + h ^ 3 := by
        simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ = _ := by rw [ha, hh, zero_mul, add_zero, add_zero]
  rw [he, map_nsmul, hq, parameter_count hb ht hs]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- A quartic frame, with no incidence at infinity and no multiple roots,
has precisely 24 distinct null parameters. -/
theorem general_pencil {A : Rows} (hb : ∀ i j, (A i j).natDegree ≤ 4)
    (ht : ¬ NullIncidence (layer A 4)) (hs : (incidencePolynomial A).Separable) :
    (parameters A).card = 24 ∧
    ∀ z, z ∈ parameters A ↔ NullIncidence (specialize A z) :=
  ⟨parameter_count hb ht hs, mem_parameters hs⟩

/-- After dividing out the forced zero the parameters are precisely the
nonzero solutions of the original incidence problem. -/
theorem mem_residual {A : Rows} (h0 : layer A 0 = 0)
    (h1 : ¬ NullIncidence (layer A 1)) (hs : (incidencePolynomial (residual A)).Separable)
    (z : ℂ) :
    z ∈ parameters (residual A) ↔ z ≠ 0 ∧ NullIncidence (specialize A z) := by
  rw [mem_parameters hs, ← incidencePolynomial_zero_iff, ← incidencePolynomial_zero_iff,
    incidencePolynomial_factor h0, eval_mul, eval_pow, eval_X]
  by_cases hz : z = 0
  · subst z
    simp [residual_nonzero h1]
  · simp [hz]

/-- A line through the identity loses six solutions, all at the identity. -/
theorem identity_pencil {A : Rows} (hb : ∀ i j, (A i j).natDegree ≤ 4)
    (ht : ¬ NullIncidence (layer A 4)) (h0 : layer A 0 = 0)
    (h1 : ¬ NullIncidence (layer A 1)) (hs : (incidencePolynomial (residual A)).Separable) :
    rootMultiplicity 0 (incidencePolynomial A) = 6 ∧
    (parameters (residual A)).card = 18 ∧
    ∀ z, z ∈ parameters (residual A) ↔ z ≠ 0 ∧ NullIncidence (specialize A z) := by
  have hb' : ∀ i j, ((residual A) i j).natDegree ≤ 3 := by
    intro i j
    rw [residual, Matrix.map_apply, natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_le_sub_right (hb i j) 1
  have hl : layer (residual A) 3 = layer A 4 := by
    ext i j
    exact coeff_divX
  refine ⟨incidencePolynomial_multiplicity h0 h1, parameter_count hb' ?_ hs,
    mem_residual h0 h1 hs⟩
  rwa [hl]

/-- Parameterisation of a fixed-axis pencil by a traceless direction. -/
def axisLine (b : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) := 1 + z • b

theorem axisLine_adjugate {b : Matrix (Fin 2) (Fin 2) ℂ} (hb : b.trace = 0) (z : ℂ) :
    (axisLine b z).adjugate = axisLine b (-z) := by
  rw [Matrix.trace_fin_two, add_eq_zero_iff_eq_neg] at hb
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisLine, hb]

/-- Distinct parameters cannot represent the same projective matrix. -/
theorem axisLine_injective {b : Matrix (Fin 2) (Fin 2) ℂ} (hb : b.trace = 0) (hne : b ≠ 0)
    {z w c : ℂ} (h : axisLine b z = c • axisLine b w) : z = w := by
  have he := congrArg Matrix.trace h
  simp [axisLine, trace_add, trace_smul, hb] at he
  have hc : c = 1 := he
  rw [hc, one_smul] at h
  exact smul_left_injective ℂ hne (add_left_cancel h)

private theorem pair_count (s : Finset ℂ) (hc : s.card = 18)
    (hinv : ∀ z ∈ s, -z ∈ s ∧ -z ≠ z) :
    (s.image (fun z => z ^ 2)).card = 9 := by
  have he : s.card = (s.image (fun z => z ^ 2)).card * 2 := by
    calc
      _ = ∑ t ∈ s.image (fun z => z ^ 2), (s.filter (fun z => z ^ 2 = t)).card :=
        Finset.card_eq_sum_card_image (fun z => z ^ 2) s
      _ = ∑ _ ∈ s.image (fun z => z ^ 2), 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hm, hn⟩ := hinv z hz
        have hf : s.filter (fun w => w ^ 2 = z ^ 2) = {z, -z} := by
          ext w
          rw [Finset.mem_filter, sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hf, Finset.card_pair hn.symm]
      _ = _ := by simp
  omega

/-- The off-diagonal block of the Legendre matrix after multiplication
by D³. In the pure quaternion model ⟨a,b⟩ = -tr(ab)/2 and g acts via
g b adj(g)/D. -/
def crossBlock (u : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    let t := -((u i * g) * (u j * g.adjugate)).trace / 2
    (5 * t ^ 3 - 3 * g.det ^ 2 * t) / 2

/-- D¹⁸ times the six-axis determinant, with denominators cleared. -/
def clearedGram (u : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let H := g.det ^ 3 • crossBlock u 1
  let L := crossBlock u g
  (Matrix.fromBlocks H L Lᵀ H).det

/-- Taking the adjugate interchanges the two triples. The two permutations
of the rows and columns have the same sign. -/
theorem clearedGram_adjugate (u : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) : clearedGram u g.adjugate = clearedGram u g := by
  have hd : g.adjugate.det = g.det := by simp [Matrix.det_adjugate]
  have ha : g.adjugate.adjugate = g := by
    rw [Matrix.adjugate_adjugate g (by decide)]
    simp
  have hL : crossBlock u g.adjugate = (crossBlock u g)ᵀ := by
    ext i j
    simp only [crossBlock, Matrix.of_apply, Matrix.transpose_apply, hd, ha]
    rw [Matrix.trace_mul_comm (u i * g.adjugate) (u j * g)]
  let H := g.det ^ 3 • crossBlock u 1
  let L := crossBlock u g
  let e := Equiv.sumComm (Fin 3) (Fin 3)
  have he : Matrix.fromBlocks H Lᵀ L H = (Matrix.fromBlocks H L Lᵀ H).submatrix e e := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold clearedGram
  dsimp only
  rw [hL, hd, Matrix.transpose_transpose, he, Matrix.det_submatrix_equiv_self]

/-- The incidence determinant is proportional to D¹² times the six-axis
determinant on nonsingular matrices. This is the geometric comparison of
the two descriptions of the common cubic. -/
def GramRestriction (b : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ[X]) : Prop :=
  ∃ (u : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ), c ≠ 0 ∧
    ∀ z, (axisLine b z).det ≠ 0 →
      (axisLine b z).det ^ 6 * p.eval z = c * clearedGram u (axisLine b z)

/-- The Legendre determinant gives evenness on the entire parameter line,
including the two points where the matrix can be singular. -/
theorem axisLine_even {b : Matrix (Fin 2) (Fin 2) ℂ} (hb : b.trace = 0)
    {p : ℂ[X]} (hp : GramRestriction b p) (z : ℂ) : p.eval (-z) = p.eval z := by
  obtain ⟨u, c, _, he⟩ := hp
  let D : ℂ[X] := (1 + X * C (b 0 0)) * (1 + X * C (b 1 1)) -
    (X * C (b 0 1)) * (X * C (b 1 0))
  have hd (w : ℂ) : D.eval w = (axisLine b w).det := by
    simp [D, Matrix.det_fin_two, axisLine]
    ring
  have hD : D ≠ 0 := by
    intro h
    simpa [h, axisLine] using hd 0
  have hprod : D ^ 6 * p.comp (-X) = D ^ 6 * p := by
    apply Polynomial.funext
    intro w
    rw [eval_mul, eval_mul, eval_pow, hd, eval_comp, eval_neg, eval_X]
    have hdet : (axisLine b (-w)).det = (axisLine b w).det := by
      rw [← axisLine_adjugate hb, Matrix.det_adjugate]
      simp
    by_cases hw : (axisLine b w).det = 0
    · simp [hw]
    · have hminus := he (-w) (hdet ▸ hw)
      rw [hdet, ← axisLine_adjugate hb, clearedGram_adjugate] at hminus
      exact hminus.trans (he w hw).symm
  have h := mul_left_cancel₀ (pow_ne_zero 6 hD) hprod
  simpa using congrArg (Polynomial.eval z) h

/-- The nonzero null parameters fall into nine pairs under projective
matrix inversion. Squaring the parameter records exactly its orbit under
negation. The hypotheses on the line state how the geometric invariant
restricts and exclude singular matrices among the residual solutions. -/
theorem nine_inverse_pairs {A : Rows} (hb : ∀ i j, (A i j).natDegree ≤ 4)
    (ht : ¬ NullIncidence (layer A 4)) (h0 : layer A 0 = 0)
    (h1 : ¬ NullIncidence (layer A 1)) (hs : (incidencePolynomial (residual A)).Separable)
    {b : Matrix (Fin 2) (Fin 2) ℂ} (htr : b.trace = 0) (hne : b ≠ 0)
    (hp : GramRestriction b (incidencePolynomial A))
    (hreg : ∀ z, z ≠ 0 → NullIncidence (specialize A z) → (axisLine b z).det ≠ 0) :
    let s := parameters (residual A)
    s.card = 18 ∧ (s.image (fun z => z ^ 2)).card = 9 ∧
    ∀ z ∈ s, -z ∈ s ∧ -z ≠ z ∧
      (∀ c : ℂ, axisLine b (-z) ≠ c • axisLine b z) ∧
      (axisLine b z).det ≠ 0 ∧
      axisLine b z * axisLine b (-z) = (axisLine b z).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨_, hc, hm⟩ := identity_pencil hb ht h0 h1 hs
  have hn : ∀ z ∈ parameters (residual A), -z ∈ parameters (residual A) ∧ -z ≠ z := by
    intro z hz
    obtain ⟨hz0, hzN⟩ := (hm z).mp hz
    refine ⟨(hm (-z)).mpr ⟨neg_ne_zero.mpr hz0, ?_⟩, (neg_ne_self ℂ ℂ).mpr hz0⟩
    rwa [← incidencePolynomial_zero_iff, axisLine_even htr hp, incidencePolynomial_zero_iff]
  refine ⟨hc, pair_count _ hc hn, ?_⟩
  intro z hz
  obtain ⟨hmz, hdiff⟩ := hn z hz
  obtain ⟨hz0, hzN⟩ := (hm z).mp hz
  refine ⟨hmz, hdiff, fun _ h => hdiff (axisLine_injective htr hne h), hreg z hz0 hzN, ?_⟩
  rw [← axisLine_adjugate htr, Matrix.mul_adjugate]

end

end TwoIcosahedra

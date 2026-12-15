import TriangularFiniteness.Success
import TriangularFiniteness.Global
import Mathlib.GroupTheory.GroupAction.Basic

/-! The fixed letters on a single orbit in §§4–5. -/
namespace TriangularFiniteness.Local.Depth
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {I X : Type*}
  [Group I] [Fintype I] [Fintype X] [MulAction I X] [MulAction.IsPretransitive I X]

def stab (I : Type*) [Group I] [Fintype I] [MulAction I X] (o : X) :=
  (univ : Finset I).filter fun i => i • o = o

omit [Fintype X] in
/-- Uniform group elements send a fixed origin uniformly over the letters. -/
theorem samples (I : Type*) [Group I] [Fintype I] [MulAction I X] [MulAction.IsPretransitive I X]
    (o : X) (A : Finset X) :
    (univ.filter fun i : I => i⁻¹ • o ∈ A).card = A.card * (stab I o).card := by
  choose s hs using fun x : X => MulAction.exists_smul_eq I o x
  rw [← card_product]
  apply card_bij' (fun i _ => (i⁻¹ • o, i * s (i⁻¹ • o)))
    (fun p _ => p.2 * (s p.1)⁻¹)
  · intro i hi
    exact mem_product.mpr ⟨(mem_filter.mp hi).2, mem_filter.mpr
      ⟨mem_univ _, by rw [mul_smul, hs, smul_inv_smul]⟩⟩
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hh := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff.mpr hh.symm, hs]; exact hx⟩
  · intro i _
    simp
  · intro p hp
    have hh := (mem_filter.mp (mem_product.mp hp).2).2
    have ha : (p.2 * (s p.1)⁻¹)⁻¹ • o = p.1 := by
      rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff.mpr hh.symm, hs]
    simp only [ha, inv_mul_cancel_right, Prod.mk.eta]

theorem total_samples (I : Type*) [Group I] [Fintype I] [MulAction I X]
    [MulAction.IsPretransitive I X] (o : X) :
    Fintype.card I = Fintype.card X * (stab I o).card := by
  simpa using samples I o univ

/-- Matrix coordinates for the determinant-one group on this orbit.
B i is the conjugate of T by i. The transport identity is the equality
B i = (i φ(i⁻¹)) T in coordinates. -/
structure Orbit (I X R : Type*) [Group I] [MulAction I X] [CommRing R] where
  o : X
  t : Equiv.Perm X
  fixes : t o = o
  φ : I ≃* I
  compat : ∀ i x, t (i • x) = φ i • t x
  ρ : I → Mat R
  inj : Function.Injective ρ
  mul : ∀ i j, ρ (i*j) = (ρ i).mul (ρ j)
  adj : ∀ i, ρ i⁻¹ = (ρ i).adj
  special : ∀ i, (ρ i).det = 1
  T : Mat R
  full : ∀ A : Mat R, A.det = 1 → ∃ i, ρ i = A
  twists : ∀ i, T.mul (ρ i) = (ρ (φ i)).mul T

namespace Orbit
variable (O : Orbit I X R)
def B (i : I) := ((O.ρ i).mul O.T).mul (O.ρ i).adj

omit [Fintype I] [Fintype X] [MulAction.IsPretransitive I X] in
theorem transport (i : I) : O.B i = (O.ρ (i * O.φ i⁻¹)).mul O.T := by
  have assoc (A B C : Mat R) : (A.mul B).mul C = A.mul (B.mul C) := by
    simp only [Mat.mul, Mat.mk.injEq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  rw [B, ← O.adj, assoc, O.twists, O.mul, assoc]

def matrices := (stab I O.o).image O.ρ
def letters := univ.filter fun x => O.t x = x

theorem density :
    (Fintype.card I : ℝ) * ((O.letters.card : ℝ) / Fintype.card X) ≤
      ((successes fun i => ∃ A ∈ O.matrices, ((O.ρ i).mul O.T).mul (O.ρ i).adj = A.mul O.T).card : ℝ) := by
  have sub : (univ.filter fun i : I => i⁻¹ • O.o ∈ O.letters) ⊆
      (successes fun i => ∃ A ∈ O.matrices, ((O.ρ i).mul O.T).mul (O.ρ i).adj = A.mul O.T) := by
    intro i hi
    have h := (mem_filter.mp (mem_filter.mp hi).2).2
    rw [O.compat, O.fixes] at h
    exact mem_successes.mpr ⟨_, mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [mul_smul, h, smul_inv_smul]⟩,rfl⟩, O.transport i⟩
  have ne : (Fintype.card X : ℝ) ≠ 0 := by
    haveI : Nonempty X := ⟨O.o⟩
    positivity
  have h := card_le_card sub
  rw [samples] at h
  have eq : (Fintype.card I : ℝ) * ((O.letters.card : ℝ) / Fintype.card X) =
      ((O.letters.card * (stab I O.o).card : ℕ) : ℝ) := by
    rw [total_samples I O.o, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [eq]
  exact_mod_cast h

end Orbit

def scalarDepth (V : Depth R) (T : Mat R) :=
  min (V.v T.b) (min (V.v T.c) (V.v (T.a - T.d)))

variable (V : Depth R)

theorem scalar_mono (T A : Mat R) :
    V.scalarDepth T ≤ V.scalarDepth ((A.mul T).mul A.adj) := by
  have combination (x y z : R) :
      V.scalarDepth T ≤ V.v (x * T.b - y * T.c - z * (T.a-T.d)) := by
    refine le_trans ?_ (V.sub _ _)
    apply le_min
    · refine le_trans ?_ (V.sub _ _)
      rw [V.mul, V.mul]
      have := V.le T.b
      unfold scalarDepth
      omega
    · rw [V.mul]
      have := V.le T.b
      unfold scalarDepth
      omega
  unfold scalarDepth
  apply le_min
  · convert combination (A.a^2) (A.b^2) (A.a*A.b) using 2
    simp only [Mat.mul, Mat.adj]
    ring
  apply le_min
  · convert combination (-A.c^2) (-A.d^2) (-A.c*A.d) using 2
    simp only [Mat.mul, Mat.adj]
    ring
  · convert combination (-2*A.a*A.c) (-2*A.b*A.d) (-(A.a*A.d+A.b*A.c)) using 2
    simp only [Mat.mul, Mat.adj]
    ring

theorem scalar_invariant (T A : Mat R) (hA : A.det = 1) :
    V.scalarDepth ((A.mul T).mul A.adj) = V.scalarDepth T := by
  let B := ((A.mul T).mul A.adj)
  have he : (A.adj.mul B).mul A.adj.adj = T := by
    calc
      _ = Mat.mk (A.det^2*T.a) (A.det^2*T.b) (A.det^2*T.c) (A.det^2*T.d) := by
        simp only [B, Mat.mul, Mat.adj, Mat.det, Mat.mk.injEq]
        constructor
        · ring
        constructor
        · ring
        constructor <;> ring
      _ = _ := by simp [hA]
  exact le_antisymm ((V.scalar_mono B A.adj).trans_eq (congrArg _ he)) (V.scalar_mono T A)

theorem inverse_basis (j : Fin 3) (Y : Mat R) : ∃ Z, changeBasis j Z = Y := by
  fin_cases j
  · exact ⟨Y, rfl⟩
  · exact ⟨⟨Y.d,-Y.c,-Y.b,Y.a⟩, by norm_num [changeBasis]⟩
  · exact ⟨⟨Y.a+Y.b,Y.b,Y.c-Y.a+Y.d-Y.b,Y.d-Y.b⟩, by
      norm_num [changeBasis]; ring_nf⟩

namespace Orbit
variable (O : Orbit I X R)

omit [Fintype I] [Fintype X] [MulAction.IsPretransitive I X] in
theorem translate (j : Fin 3) (u v z : R) (hu : u * v = 1) :
    ∃ σ : Equiv.Perm I, ∀ i, changeBasis j (O.ρ (σ i)) =
      ((Mat.u z).mul ⟨v, 0, 0, u⟩).mul (changeBasis j (O.ρ i)) := by
  obtain ⟨Z,hZ⟩ := inverse_basis j ((Mat.u z).mul ⟨v, 0, 0, u⟩)
  have hz : Z.det = 1 := by
    rw [← basis_det j Z,hZ]
    simpa [Mat.det,Mat.mul, Mat.u, mul_comm] using hu
  obtain ⟨x,hx⟩ := O.full Z hz
  refine ⟨Equiv.mulLeft x, fun i => ?_⟩
  change changeBasis j (O.ρ (x*i)) = _
  rw [O.mul, hx, basis_mul, hZ]

theorem index [Fintype R] [Nontrivial R] (size : Fintype.card R = V.q ^ V.e) :
    (Fintype.card X : ℝ) * O.matrices.card ≤ (V.q : ℝ) ^ (3 * V.e) := by
  have b := V.determinant_one_bound size (univ.image O.ρ) (by
    intro A h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact O.special i)
  rw [card_image_of_injective _ O.inj, card_univ,total_samples I O.o] at b
  unfold matrices
  rw [card_image_of_injective _ O.inj]
  exact_mod_cast b

/-- The §4 bound on any transitive orbit with a chosen fixed letter.
The matrices give the full determinant-one group in arbitrary coordinates.
The twisting automorphism is conjugation by T on the group. -/
theorem fixed_bound [Fintype R] [Nontrivial R] (size : Fintype.card R = V.q ^ V.e)
    (hd : IsUnit O.T.det) :
    (Fintype.card X : ℝ) * ((O.letters.card : ℝ) / Fintype.card X) ^ 5 ≤
      629856 * (V.q : ℝ) ^ (7 * V.scalarDepth O.T) := by
  let U := (univ : Finset R).filter IsUnit
  have hu (x : R) : x ∈ U ↔ IsUnit x := by simp [U]
  have exist (u : U) : ∃ v, (u : R) * v = 1 := ((hu u).mp u.property).exists_right_inv
  choose v hv using exist
  choose shift left using fun (j : Fin 3) (u : U) (z : R) => O.translate j _ _ z (hv u)
  haveI : Nonempty X := ⟨O.o⟩
  have hk : 0 < (O.letters.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show O.letters.Nonempty from
      ⟨O.o,mem_filter.mpr ⟨mem_univ _, O.fixes⟩⟩)
  have hX : 0 < (Fintype.card X : ℝ) := by positivity
  refine V.matrix_estimate size U hu v hv O.ρ O.matrices O.T shift left hd O.special
    (fun i => V.scalar_invariant O.T _ (O.special i)) (by positivity)
    ((div_le_one hX).mpr (by exact_mod_cast card_le_univ _)) (by positivity)
    ?_ ?_ ?_ (O.index V size) O.density
  · exact (show (stab I O.o).Nonempty from ⟨1, mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩).image O.ρ
  · intro A hA B hB
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨x*y,mem_filter.mpr ⟨mem_univ _,by
      rw [mul_smul,(mem_filter.mp hy).2,(mem_filter.mp hx).2]⟩, O.mul x y⟩
  · intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨x⁻¹,mem_filter.mpr ⟨mem_univ _,
      inv_smul_eq_iff.mpr (mem_filter.mp hx).2.symm⟩, O.adj x⟩

theorem fibre [Fintype R] [Nontrivial R] (size : Fintype.card R = V.q ^ V.e)
    (hd : IsUnit O.T.det) {miss : Prop}
    (depth : miss → V.scalarDepth O.T = 0 ∨ (V.q ≤ 5 ∧ V.scalarDepth O.T ≤ 2)) :
    FibreBound (Fintype.card X) O.letters.card miss :=
  fibreBound_of_local (card_le_univ _) depth fun _ _ => O.fixed_bound V size hd

end Orbit
end
end TriangularFiniteness.Local.Depth

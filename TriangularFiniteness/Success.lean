import TriangularFiniteness.Exclusions
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

/-!
## Choosing a successful triangular coset (§4)

The finite uniform sample is indexed by I. Left translations by the
triangular matrices in each of the three coordinate systems act by
permutations of I. This is the only uniformity input. The three basis
changes, the choice of a coset and its density are proved below.
-/

open Finset
open scoped Classical
noncomputable section
namespace TriangularFiniteness.Local.Depth

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] [Nonempty I]

def changeBasis (j : Fin 3) (B : Mat R) : Mat R :=
  if j = 0 then B else if j = 1 then ⟨B.d, -B.c, -B.b, B.a⟩
  else ⟨B.a-B.b, B.b, B.c+B.a-B.d-B.b, B.d+B.b⟩

theorem basis_mul (j : Fin 3) (X Y : Mat R) :
    changeBasis j (X.mul Y) = (changeBasis j X).mul (changeBasis j Y) := by
  fin_cases j <;> norm_num [changeBasis, Mat.mul] <;> constructor
    <;> first | ring1 | constructor <;> first | ring1 | constructor <;> ring

private theorem basis_adj (j : Fin 3) (X : Mat R) :
    changeBasis j X.adj = (changeBasis j X).adj := by
  fin_cases j <;> norm_num [changeBasis, Mat.adj]
  ring_nf
  simp

theorem basis_det (j : Fin 3) (X : Mat R) :
    (changeBasis j X).det = X.det := by
  fin_cases j <;> norm_num [changeBasis, Mat.det] <;> ring

theorem basis_choice (V : Depth R) (B : Mat R) :
    ∃ j : Fin 3, V.v (changeBasis j B).c =
      min (V.v B.b) (min (V.v B.c) (V.v (B.a-B.d))) := by
  have hn : V.v (-B.b) = V.v B.b := by
    have h1 := V.sub 0 B.b
    have h2 := V.sub 0 (-B.b)
    rw [zero_sub, V.zero] at h1
    rw [zero_sub, neg_neg, V.zero] at h2
    have := V.le B.b
    have := V.le (-B.b)
    omega
  have h₁ := V.sub B.c B.b
  have h₂ := V.sub 0 (B.c-B.b)
  rw [V.zero, zero_sub] at h₂
  have h₃ := V.sub (B.a-B.d) (-(B.c-B.b))
  rw [show B.a-B.d- -(B.c-B.b) = B.c+B.a-B.d-B.b by ring] at h₃
  have h₄ := V.sub (B.c+B.a-B.d-B.b) (B.c-B.b)
  rw [show B.c+B.a-B.d-B.b-(B.c-B.b) = B.a-B.d by ring] at h₄
  have := V.le B.b
  let h := min (V.v B.b) (min (V.v B.c) (V.v (B.a-B.d)))
  by_cases hb : V.v B.b = h
  · exact ⟨1, hn.trans hb⟩
  by_cases hc : V.v B.c = h
  · exact ⟨0, hc⟩
  refine ⟨2, ?_⟩
  change V.v (B.c+B.a-B.d-B.b) = h
  unfold h at *
  omega

private theorem select_mean (f : I → ℝ) (a : ℝ)
    (h : Fintype.card I * a ≤ ∑ i, f i) : ∃ i, a ≤ f i := by
  by_contra! hn
  have hs := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hn i)
  simpa using (not_lt.mpr h) (by simpa using hs)

def successes {α : Type*} [Fintype α] (p : α → Prop) : Finset α := univ.filter p

private def hits (P : I → Prop) (i : I) : ℝ := if P i then 1 else 0

theorem mem_successes {α : Type*} [Fintype α] {p : α → Prop} {a : α} :
    a ∈ successes p ↔ p a := by simp [successes]

omit [Nonempty I] in
private theorem hits_sum (P : I → Prop) :
    (∑ i, hits P i) = ((successes P).card : ℝ) := by
  simp only [hits, sum_boole, successes]

omit [Nonempty I] in
private theorem select_basis (P : I → Prop) (Q : Fin 3 → I → Prop) {δ : ℝ}
    (h : Fintype.card I * δ ≤ ∑ i, hits P i)
    (hc : ∀ i, P i → ∃ j, Q j i) :
    ∃ j, Fintype.card I * (δ / 3) ≤ ∑ i, hits (Q j) i := by
  apply select_mean (fun j => ∑ i, hits (Q j) i)
  rw [sum_comm, Fintype.card_fin]
  push_cast
  have h₁ (j i) : 0 ≤ hits (Q j) i := by unfold hits; split <;> norm_num
  have h₂ : (∑ i, hits P i) ≤ ∑ i, ∑ j, hits (Q j) i := by
    apply sum_le_sum
    intro i _
    by_cases hi : P i
    · obtain ⟨j,hj⟩ := hc i hi
      have := single_le_sum (f := fun k => hits (Q k) i) (fun k _ => h₁ k i) (mem_univ j)
      simpa [hits, hi, hj] using this
    · rw [hits, if_neg hi]
      exact sum_nonneg (fun j _ => h₁ j i)
  linarith only [h, h₂]

private theorem select_triangular [Fintype R] (U : Finset R) (Q : I → Prop)
    (shift : U → R → Equiv.Perm I) {η : ℝ} (h : Fintype.card I * η ≤ ∑ i, hits Q i) :
    ∃ i, (U.card : ℝ) * (η * Fintype.card R) ≤
      ∑ u : U, ((successes fun z => Q (shift u z i)).card : ℝ) := by
  apply select_mean (fun i => ∑ u : U, ((successes fun z => Q (shift u z i)).card : ℝ))
  have hs (u : U) : (∑ i, ((successes fun z => Q (shift u z i)).card : ℝ)) =
      (Fintype.card R : ℝ) * ∑ i, hits Q i := by
    simp_rw [successes, ← sum_boole]
    rw [sum_comm]
    have he (z : R) : (∑ i, if Q (shift u z i) then (1 : ℝ) else 0) = ∑ i, hits Q i :=
      Equiv.sum_comp (shift u z) (hits Q)
    simp_rw [he]
    simp
  rw [sum_comm]
  simp_rw [hs]
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (U.card : ℝ) * Fintype.card R by positivity)
  linarith only [this]

/-- Start with a uniform finite sample B of conjugates. The permutation
shift is left multiplication by the triangular parameter in the indicated
basis. Its covariance is stated for the sample matrices. Success means
membership in the original right coset. -/
theorem success_estimate [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e)
    (U : Finset R) (hu : ∀ x, x ∈ U ↔ IsUnit x) (v : U → R)
    (hv : ∀ u : U, (u : R) * v u = 1)
    (B : I → Mat R) (G : Finset (Mat R)) (T : Mat R)
    (shift : Fin 3 → U → R → Equiv.Perm I)
    (cov : ∀ j u z i, changeBasis j (B (shift j u z i)) =
      (diagonalConjugate (changeBasis j (B i)) u (v u)).M z)
    {d : R} {h : ℕ} {δ m : ℝ} (hd : IsUnit d)
    (hdet : ∀ i, (B i).det = d)
    (depth : ∀ i, min (V.v (B i).b) (min (V.v (B i).c) (V.v ((B i).a-(B i).d))) = h)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 0 ≤ m)
    (hne : G.Nonempty) (hmul : ∀ X ∈ G, ∀ Y ∈ G, X.mul Y ∈ G)
    (hadj : ∀ X ∈ G, X.adj ∈ G)
    (index : m * G.card ≤ (V.q : ℝ) ^ (3 * V.e))
    (density : (Fintype.card I : ℝ) * δ ≤
      ((successes fun i => ∃ X ∈ G, B i = X.mul T).card : ℝ)) :
    m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * h) := by
  let P (i : I) := ∃ X ∈ G, B i = X.mul T
  let Q (j : Fin 3) (i : I) := P i ∧ V.v (changeBasis j (B i)).c = h
  have hp : (Fintype.card I : ℝ) * δ ≤ ∑ i, hits P i := by
    rw [hits_sum]
    exact density
  obtain ⟨j, hj⟩ := select_basis P Q hp (by
    intro i hi
    obtain ⟨j, hj⟩ := V.basis_choice (B i)
    exact ⟨j, hi, hj.trans (depth i)⟩)
  obtain ⟨i, hi⟩ := select_triangular U (Q j) (shift j) hj
  let Z := fun u : U => successes fun z => Q j (shift j u z i)
  let A := fun u : U => diagonalConjugate (changeBasis j (B i)) u (v u)
  let K := G.image (changeBasis j)
  have hc (u : U) : (A u).c = (changeBasis j (B i)).c * (u : R)^2 :=
    (diagonal_entries _ _ _ (hv u)).1
  have hd' (u : U) : (A u).det = d := by
    unfold A
    rw [(diagonal_entries _ _ _ (hv u)).2, basis_det, hdet]
  have hpos : 0 < U.card := card_pos.mpr ⟨1, (hu 1).mpr isUnit_one⟩
  have hhit : ∃ u, (Z u).Nonempty := by
    by_contra! hh
    have hz : (∑ u, ((Z u).card : ℝ)) = 0 := by
      exact sum_eq_zero fun u _ => by simp [not_nonempty_iff_eq_empty.mp (hh u)]
    have hzero := hi.trans_eq hz
    exact (not_le_of_gt (by positivity)) hzero
  have hc' : V.v (changeBasis j (B i)).c = h := by
    obtain ⟨u, z, hz⟩ := hhit
    have ht := (mem_successes.mp hz).2
    rw [cov] at ht
    have hh : ((A u).M z).c = (A u).c := by simp [Mat.M, Mat.mul, Mat.u]
    change V.v ((A u).M z).c = h at ht
    have hu' := (V.isUnit_iff_zero u).mp ((hu u).mp u.property)
    rw [hh, hc, pow_two, V.mul, V.mul, hu', add_zero, Nat.min_zero, add_zero,
      min_eq_right (V.le _)] at ht
    exact ht
  rw [← hc']
  refine V.local_estimate size U hu A Z K (changeBasis j T) hd hc hd' hδ hδ' hm
    ?_ (hne.image _) ?_ ?_ ?_ ?_
  · rw [size, Nat.cast_pow] at hi
    exact hi
  · intro X hX Y hY
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨_, hmul x hx y hy, basis_mul _ _ _⟩
  · intro X hX
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    exact mem_image.mpr ⟨_, hadj x hx, basis_adj _ _⟩
  · have hh : K.card ≤ G.card := card_image_le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hm).trans index
  · intro u z hz
    obtain ⟨X, hX, he⟩ := (mem_successes.mp hz).1
    refine ⟨changeBasis j X, mem_image_of_mem _ hX, ?_⟩
    unfold A
    rw [← cov, he, basis_mul]

/-- For determinant-one sample matrices X and Y, left translation by
the triangular element in the changed basis gives exactly the covariance
used above. This identity is polynomial and needs no invertibility. -/
theorem triangular_covariance (X Y T : Mat R) (j : Fin 3) (u v z : R)
    (hy : changeBasis j Y = ((Mat.u z).mul ⟨v, 0, 0, u⟩).mul (changeBasis j X)) :
    changeBasis j ((Y.mul T).mul Y.adj) =
      (diagonalConjugate (changeBasis j ((X.mul T).mul X.adj)) u v).M z := by
  simp only [basis_mul, basis_adj, hy]
  generalize changeBasis j X = A
  generalize changeBasis j T = B
  simp only [Mat.M, diagonalConjugate, Mat.mul, Mat.u, Mat.adj, Mat.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem conjugate_det (X T : Mat R) (hX : X.det = 1) :
    ((X.mul T).mul X.adj).det = T.det := by
  calc
    _ = X.det ^ 2 * T.det := by simp only [Mat.det, Mat.mul, Mat.adj]; ring
    _ = _ := by rw [hX, one_pow, one_mul]

/-- Matrix formulation with the sample translated by the triangular
elements. The common scalar depth of the conjugates is an input. -/
theorem matrix_estimate [Fintype R] [Nontrivial R] (V : Depth R)
    (size : Fintype.card R = V.q ^ V.e)
    (U : Finset R) (hu : ∀ x, x ∈ U ↔ IsUnit x) (v : U → R)
    (hv : ∀ u : U, (u : R) * v u = 1)
    (X : I → Mat R) (G : Finset (Mat R)) (T : Mat R)
    (shift : Fin 3 → U → R → Equiv.Perm I)
    (left : ∀ j u z i, changeBasis j (X (shift j u z i)) =
      ((Mat.u z).mul ⟨v u, 0, 0, u⟩).mul (changeBasis j (X i)))
    {h : ℕ} {δ m : ℝ} (hd : IsUnit T.det) (hdet : ∀ i, (X i).det = 1)
    (depth : ∀ i, let B := ((X i).mul T).mul (X i).adj
                  min (V.v B.b) (min (V.v B.c) (V.v (B.a-B.d))) = h)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 0 ≤ m)
    (hne : G.Nonempty) (hmul : ∀ A ∈ G, ∀ B ∈ G, A.mul B ∈ G)
    (hadj : ∀ A ∈ G, A.adj ∈ G)
    (index : m * G.card ≤ (V.q : ℝ) ^ (3 * V.e))
    (density : (Fintype.card I : ℝ) * δ ≤
      ((successes fun i => ∃ A ∈ G, ((X i).mul T).mul (X i).adj = A.mul T).card : ℝ)) :
    m * δ ^ 5 ≤ 629856 * (V.q : ℝ) ^ (7 * h) :=
  V.success_estimate size U hu v hv (fun i => ((X i).mul T).mul (X i).adj) G T shift
    (fun j u z i => triangular_covariance _ _ _ _ _ _ _ (left j u z i))
    hd (fun i => conjugate_det _ _ (hdet i)) depth hδ hδ' hm hne hmul hadj index density

end TriangularFiniteness.Local.Depth

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lifting a sphere stabilizer through the congruence filtration

We use coordinates on traceless matrices over a commutative algebra B over K.
The calculation works over the ground field in the inert and split cases alike.
-/

namespace FourteenCovers
namespace Lifting

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Coordinates (a,b,c) on the traceless matrices. -/
abbrev V (B : Type*) := B × B × B

def matrix (x : V B) : Matrix (Fin 2) (Fin 2) B :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then x.1 else x.2.1)
    else (if j = 0 then x.2.2 else -x.1)

def bracket (x y : V B) : V B :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1,
   2 * (x.1 * y.2.1 - x.2.1 * y.1),
   2 * (x.2.2 * y.1 - x.1 * y.2.2))

theorem matrix_bracket (x y : V B) :
    matrix (bracket x y) = matrix x * matrix y - matrix y * matrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matrix, bracket, Fin.sum_univ_two] <;> ring

/-- Two brackets suffice when two is invertible. -/
theorem sum_two (δ : B) (hδ : 2 * δ = 1) (x : V B) :
    ∃ a b c d : V B, bracket a b + bracket c d = x := by
  refine ⟨(0, x.1, 0), (0, 0, 1), (δ, 0, 0), (0, x.2.1, -x.2.2), ?_⟩
  ext <;> simp [bracket, ← mul_assoc, hδ]

/-- A non-eigenform takes independent values on z and Tz, where T is multiplication by t. -/
theorem find_z (f : V B →ₗ[K] K) (t : B)
    (hmix : ¬ ∃ c : K, ∀ x, f (t • x) = c * f x) :
    ∃ z, f z = 0 ∧ f (t • z) = 1 := by
  have hex : ∃ x, f x = 0 ∧ f (t • x) ≠ 0 := by
    by_contra! h
    apply hmix
    by_cases hz : ∀ x, f x = 0
    · exact ⟨0, fun x => by simp [hz]⟩
    push_neg at hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨(f y)⁻¹ * f (t • y), fun x => ?_⟩
    have hh := h (x - (f x * (f y)⁻¹) • y)
      (by rw [map_sub, f.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one, sub_self])
    rw [smul_sub, smul_comm t, map_sub, f.map_smul, smul_eq_mul, sub_eq_zero] at hh
    rw [hh]
    ring
  obtain ⟨x, hx, ht⟩ := hex
  refine ⟨(f (t • x))⁻¹ • x, by simp [hx], ?_⟩
  rw [smul_comm t, map_smul, smul_eq_mul, inv_mul_cancel₀ ht]

/-- Replacing x, y by x−aTz, y−bTz changes the bracket by [z,T(ay−bx)].
The last argument can again be changed by any multiple of Tz. -/
theorem correction (x y z : V B) (t : B) (a b c : K) :
    bracket (x - a • t • z) (y - b • t • z) +
      bracket z (t • (a • y - b • x) - c • t • z) = bracket x y := by
  ext <;> simp [bracket, Algebra.smul_def] <;> ring

/-- Any bracket is the sum of two brackets with all four arguments in the hyperplane. -/
theorem mixed_brackets (f : V B →ₗ[K] K) (t : B)
    (hmix : ¬ ∃ c : K, ∀ x, f (t • x) = c * f x) (x y : V B) :
    ∃ a b c d, f a = 0 ∧ f b = 0 ∧ f c = 0 ∧ f d = 0 ∧
      bracket a b + bracket c d = bracket x y := by
  obtain ⟨z, hz, ht⟩ := find_z f t hmix
  let u := t • (f x • y - f y • x)
  have project (v : V B) : f (v - f v • t • z) = 0 := by simp [ht]
  exact ⟨_, _, z, _, project x, project y, hz, project u, correction x y z t (f x) (f y) (f u)⟩


variable {G : Type*} [Group G]

/-- Leading coefficients in a finite filtration. They are used only on the indicated
subgroups. Neither surjectivity nor existence of compatible lifts is assumed. The only
commutator formula needed is the one with the first input in the first subgroup. -/
structure Filtration (G B : Type*) [Group G] [CommRing B] where
  e : ℕ
  P : ℕ → Subgroup G
  coeff : ℕ → G → V B
  last : P e = ⊥
  mul : ∀ {i a b}, 1 ≤ i → i < e → a ∈ P i → b ∈ P i →
    coeff i (a * b) = coeff i a + coeff i b
  ker : ∀ {i a}, 1 ≤ i → i < e → a ∈ P i → (coeff i a = 0 ↔ a ∈ P (i+1))
  comm : ∀ {i a b}, 1 ≤ i → i+1 < e → a ∈ P 1 → b ∈ P i →
    a * b * a⁻¹ * b⁻¹ ∈ P (i+1) ∧
    coeff (i+1) (a * b * a⁻¹ * b⁻¹) = bracket (coeff 1 a) (coeff i b)

namespace Filtration

variable (F : Filtration G B) (H : Subgroup G)

/-- A leading coefficient attained in H at level i. -/
def Hit (i : ℕ) (x : V B) : Prop := ∃ a ∈ H, a ∈ F.P i ∧ F.coeff i a = x

theorem hit_add {i : ℕ} (hi : 1 ≤ i) (he : i < F.e) {x y : V B}
    (hx : F.Hit H i x) (hy : F.Hit H i y) : F.Hit H i (x + y) := by
  obtain ⟨a, ha, ha', rfl⟩ := hx
  obtain ⟨b, hb, hb', rfl⟩ := hy
  exact ⟨a * b, H.mul_mem ha hb, (F.P i).mul_mem ha' hb', F.mul hi he ha' hb'⟩

theorem hit_bracket {i : ℕ} (hi : 1 ≤ i) (he : i+1 < F.e) {x y : V B}
    (hx : F.Hit H 1 x) (hy : F.Hit H i y) : F.Hit H (i+1) (bracket x y) := by
  obtain ⟨a, ha, ha', rfl⟩ := hx
  obtain ⟨b, hb, hb', rfl⟩ := hy
  exact ⟨a * b * a⁻¹ * b⁻¹, H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
    (H.inv_mem hb), F.comm hi he ha' hb'⟩

/-- If the kernel of f occurs at levels one and i, the next layer is full.
The zero form includes the case of the full first layer. -/
theorem fill_next (δ : B) (hδ : 2 * δ = 1) (f : V B →ₗ[K] K) (t : B)
    (hmix : f = 0 ∨ ¬ ∃ c : K, ∀ x, f (t • x) = c * f x)
    (first : ∀ x, f x = 0 → F.Hit H 1 x)
    {i : ℕ} (hi : 1 ≤ i) (he : i+1 < F.e)
    (current : ∀ x, f x = 0 → F.Hit H i x) (v : V B) : F.Hit H (i+1) v := by
  have hb (x y : V B) : F.Hit H (i+1) (bracket x y) := by
    rcases hmix with h | h
    · exact F.hit_bracket H hi he (first x (by simp [h])) (current y (by simp [h]))
    obtain ⟨a,b,c,d,ha,hb,hc,hd,eq⟩ := mixed_brackets f t h x y
    rw [← eq]
    exact F.hit_add H (by omega) he
      (F.hit_bracket H hi he (first a ha) (current b hb))
      (F.hit_bracket H hi he (first c hc) (current d hd))
  obtain ⟨a,b,c,d,rfl⟩ := sum_two δ hδ v
  exact F.hit_add H (by omega) he (hb a b) (hb c d)

/-- Fullness of all higher layers, with no restriction on the length. -/
theorem fill_layers (δ : B) (hδ : 2 * δ = 1) (f : V B →ₗ[K] K) (t : B)
    (hmix : f = 0 ∨ ¬ ∃ c : K, ∀ x, f (t • x) = c * f x)
    (first : ∀ x, f x = 0 → F.Hit H 1 x)
    {j : ℕ} (hj : 2 ≤ j) (he : j < F.e) (v : V B) : F.Hit H j v := by
  induction j, hj using Nat.le_induction generalizing v with
  | base => exact F.fill_next H δ hδ f t hmix first (i := 1) le_rfl he first v
  | succ i hi ih =>
    exact F.fill_next H δ hδ f t hmix first (by omega) he
      (fun x _ => ih (by omega) x) v

/-- Descend from the trivial final subgroup by cancelling a coefficient at a time. -/
theorem descend (e₂ : 2 ≤ F.e)
    (full : ∀ j, 2 ≤ j → j < F.e → ∀ v, F.Hit H j v) : F.P 2 ≤ H := by
  suffices ∀ j, 2 ≤ j → j ≤ F.e → F.P j ≤ H from this 2 le_rfl e₂
  intro j hj hje
  induction hje using Nat.decreasingInduction with
  | self => rw [F.last]; exact bot_le
  | of_succ j he ih =>
    intro a ha
    obtain ⟨b, hb, hb', eq⟩ := full j hj he (F.coeff j a)
    have hba := (F.P j).mul_mem ((F.P j).inv_mem hb') ha
    have hzero : F.coeff j (b⁻¹ * a) = 0 := by
      have hh := F.mul (by omega) he hb' hba
      rw [mul_inv_cancel_left, eq] at hh
      exact (add_eq_left.mp hh.symm)
    have hc := ih (by omega) ((F.ker (by omega) he hba).mp hzero)
    simpa using H.mul_mem hb hc

/-- Rigidity at the square for a full first layer or a mixed first-layer hyperplane. -/
theorem square (e₂ : 2 ≤ F.e) (δ : B) (hδ : 2 * δ = 1)
    (f : V B →ₗ[K] K) (t : B)
    (hmix : f = 0 ∨ ¬ ∃ c : K, ∀ x, f (t • x) = c * f x)
    (first : ∀ x, f x = 0 → F.Hit H 1 x) : F.P 2 ≤ H :=
  F.descend H e₂ fun _ hj he => F.fill_layers H δ hδ f t hmix first hj he

end Filtration


open Matrix

abbrev Axis := Fin 6
variable {p : ℕ} [CharP K p]

private theorem signed_sum (s : Finset Axis) (g : Axis → K)
    (hs : ∀ i ∈ s, g i = 1 ∨ g i = -1) :
    ∃ a b : ℕ, a + b = s.card ∧ ∑ i ∈ s, g i = (a : K) - b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,hab,he⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, he]
    rcases hs i (Finset.mem_insert_self _ _) with h | h
    · exact ⟨a+1,b,by omega,by rw [h, Nat.cast_add, Nat.cast_one]; ring⟩
    · exact ⟨a,b+1,by omega,by rw [h, Nat.cast_add, Nat.cast_one]; ring⟩

private theorem cast_below (hp : 5 < p) {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5)
    (h : (a : K) = b) : a = b :=
  (CharP.natCast_eq_natCast K p).mp h |>.eq_of_lt_of_lt (by omega) (by omega)

/-- A signed vector of support 1, 2, 3 or 5 cannot be an eigenvector of a
zero-diagonal sign matrix whose square is five, in characteristic greater than five. -/
theorem signed_not_eigen (hp : 5 < p) (C : Matrix Axis Axis K)
    (diag : ∀ i, C i i = 0) (off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (sq : C * C = (5 : K) • (1 : Matrix Axis Axis K))
    (v : Axis → K) (s : Finset Axis) (hz : ∀ i ∉ s, v i = 0)
    (hs : ∀ i ∈ s, v i = 1 ∨ v i = -1)
    (size : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 5) :
    ¬ ∃ c : K, C *ᵥ v = c • v := by
  rintro ⟨c, he⟩
  have row (i : Axis) : ∑ j ∈ s, C i j * v j = c * v i := by
    rw [Finset.sum_subset (Finset.subset_univ s)
      (fun j _ hj => by rw [hz j hj, mul_zero])]
    exact congrFun he i
  by_cases h2 : s.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h2
    have hi := hs i (by simp)
    have hj := hs j (by simp)
    have hrow := row i
    rw [Finset.sum_pair hij, diag, zero_mul, zero_add] at hrow
    have hc : c * c = 1 := by
      have hh := congrArg (fun x => x * x) hrow
      rcases off i j hij with h | h <;> rcases hi with h' | h' <;>
        rcases hj with h'' | h'' <;> simpa [h, h', h''] using hh.symm
    have h5 : (5 : K) • v = v := by
      calc
        _ = C *ᵥ (C *ᵥ v) := by rw [mulVec_mulVec, sq, smul_mulVec, one_mulVec]
        _ = v := by rw [he, mulVec_smul, he, smul_smul, hc, one_smul]
    have hn : (5 : K) = 1 := by
      have h := congrFun h5 i
      rcases hi with h' | h' <;> simpa [h'] using h
    have := cast_below (K := K) hp (a := 5) (b := 1) le_rfl (by decide)
      (by simpa using hn)
    omega
  have hlt : s.card < (Finset.univ : Finset Axis).card := by simp [Axis]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have signs (j) (hj : j ∈ s) : C i j * v j = 1 ∨ C i j * v j = -1 := by
    have hij : i ≠ j := by rintro rfl; contradiction
    rcases off i j hij with h | h <;> rcases hs j hj with h' | h' <;> simp [h, h']
  obtain ⟨a,b,hab,heq⟩ := signed_sum s _ signs
  rw [row, hz i hi, mul_zero, eq_comm, sub_eq_zero] at heq
  have := cast_below hp (by omega) (by omega) heq
  omega


open Module

/-- Row i records the coordinates of t times the i-th axis. -/
noncomputable def axisMatrix (v : Basis Axis K (V B)) (t : B) : Matrix Axis Axis K :=
  Matrix.of fun i j => v.repr (t • v i) j

/-- The input about the rotations. They act doubly transitively on the axes,
commute with multiplication by t, and preserve C with the indicated signs. -/
def AxisSymmetry (v : Basis Axis K (V B)) (t : B) (C : Matrix Axis Axis K) : Prop :=
  ∀ i j k l : Axis, i ≠ j → k ≠ l →
    ∃ (σ : Equiv.Perm Axis) (ε : Axis → K) (g : V B →ₗ[K] V B),
      σ i = k ∧ σ j = l ∧
      (∀ a, ε a * ε a = 1) ∧ (∀ a, g (v a) = ε a • v (σ a)) ∧
      (∀ x, g (t • x) = t • g x) ∧
      (∀ a b, C (σ a) (σ b) = ε a * ε b * C a b)

theorem axis_transport (v : Basis Axis K (V B)) (t : B)
    (σ : Equiv.Perm Axis) (ε : Axis → K) (g : V B →ₗ[K] V B)
    (he : ∀ a, ε a * ε a = 1) (hg : ∀ a, g (v a) = ε a • v (σ a))
    (ht : ∀ x, g (t • x) = t • g x) (i j : Axis) :
    axisMatrix v t (σ i) (σ j) = ε i * ε j * axisMatrix v t i j := by
  have eq : ∑ a, v.repr (t • v i) a • (ε a • v (σ a)) = ε i • (t • v (σ i)) := by
    simp_rw [← hg, ← g.map_smul, ← map_sum, v.sum_repr, ht, hg, smul_comm t]
  have h := congrArg (v.coord (σ j)) eq
  simp [map_sum, Basis.coord_apply, Finsupp.single_apply, smul_eq_mul] at h
  change v.repr (t • v (σ i)) (σ j) = ε i * ε j * v.repr (t • v i) j
  calc
    _ = ε i * (ε i * v.repr (t • v (σ i)) (σ j)) := by rw [← mul_assoc, he, one_mul]
    _ = _ := by rw [← h]; ring

/-- A commuting multiplication has the form aI+bC. A nonscalar t forces b ≠ 0. -/
theorem centralizer (v : Basis Axis K (V B)) (t : B) (C : Matrix Axis Axis K)
    (nonscalar : ∀ a : K, t ≠ algebraMap K B a)
    (diag : ∀ i, C i i = 0) (off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (rot : AxisSymmetry v t C) :
    ∃ a b : K, b ≠ 0 ∧ axisMatrix v t = a • (1 : Matrix Axis Axis K) + b • C := by
  let M := axisMatrix v t
  let a := M 0 0
  let b := M 0 1 * C 0 1
  have hC : C 0 1 * C 0 1 = 1 := by
    rcases off 0 1 (by decide) with h | h <;> simp [h]
  have hdiag (i : Axis) : M i i = a := by
    obtain ⟨j,hj⟩ : ∃ j : Axis, i ≠ j := by
      by_cases hi : i = 0
      · exact ⟨1, by subst i; decide⟩
      · exact ⟨0, hi⟩
    obtain ⟨σ,ε,g,h0,_,he,hg,ht,_⟩ := rot 0 1 i j (by decide) hj
    rw [← h0, show M = axisMatrix v t from rfl, axis_transport v t σ ε g he hg ht, he, one_mul]
  have hoff (i j : Axis) (hij : i ≠ j) : M i j = b * C i j := by
    obtain ⟨σ,ε,g,h0,h1,he,hg,ht,hc⟩ := rot 0 1 i j (by decide) hij
    change M i j = M 0 1 * C 0 1 * C i j
    rw [← h0, ← h1, show M = axisMatrix v t from rfl, axis_transport v t σ ε g he hg ht, hc]
    calc
      _ = ε 0 * ε 1 * axisMatrix v t 0 1 * (C 0 1 * C 0 1) := by rw [hC, mul_one]
      _ = _ := by ring
  have form : M = a • (1 : Matrix Axis Axis K) + b • C := by
    ext i j
    by_cases h : i = j
    · subst j; simp [hdiag, diag]
    · simp [h, hoff i j h]
  refine ⟨a,b,?_,form⟩
  intro hb
  have hs (i : Axis) : t • v i = a • v i := by
    calc
      _ = ∑ j, M i j • v j := (v.sum_repr _).symm
      _ = _ := by simp [form, hb, Matrix.one_apply]
  have ha (x : V B) : t • x = a • x := by
    rw [← v.sum_repr x, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_comm t, hs, smul_comm a]
  apply nonscalar a
  simpa [Algebra.smul_def] using congrArg Prod.fst (ha (1,0,0))


/-- Either use the rotation action or give the multiplication table directly. -/
theorem matrix_form (v : Basis Axis K (V B)) (t : B) (C : Matrix Axis Axis K)
    (nonscalar : ∀ a : K, t ≠ algebraMap K B a)
    (diag : ∀ i, C i i = 0) (off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (data : AxisSymmetry v t C ∨ axisMatrix v t = C) :
    ∃ a b : K, b ≠ 0 ∧ axisMatrix v t = a • (1 : Matrix Axis Axis K) + b • C := by
  rcases data with rot | eq
  · exact centralizer v t C nonscalar diag off rot
  · exact ⟨0,1,one_ne_zero,by simp [eq]⟩

/-- The non-eigenvector test applies to multiplication by any nonscalar t.
No choice of a square root or matching of geometric eigenspaces is required. -/
theorem signed_mixed (hp : 5 < p) (v : Basis Axis K (V B)) (t : B) (C : Matrix Axis Axis K)
    (nonscalar : ∀ a : K, t ≠ algebraMap K B a)
    (diag : ∀ i, C i i = 0) (off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (sq : C * C = (5 : K) • (1 : Matrix Axis Axis K))
    (rot : AxisSymmetry v t C ∨ axisMatrix v t = C) (f : V B →ₗ[K] K) (s : Finset Axis)
    (hz : ∀ i ∉ s, f (v i) = 0) (hs : ∀ i ∈ s, f (v i) = 1 ∨ f (v i) = -1)
    (size : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 5) :
    ¬ ∃ c : K, ∀ x, f (t • x) = c * f x := by
  rintro ⟨c, hc⟩
  let w := fun i => f (v i)
  have he : axisMatrix v t *ᵥ w = c • w := by
    funext i
    have eq := congrArg f (v.sum_repr (t • v i))
    rw [map_sum, hc] at eq
    simp_rw [f.map_smul, smul_eq_mul] at eq
    exact eq
  obtain ⟨a,b,hb,hm⟩ := matrix_form v t C nonscalar diag off rot
  rw [hm, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at he
  apply signed_not_eigen hp C diag off sq w s hz hs size
  refine ⟨b⁻¹ * (c - a), ?_⟩
  rw [MulAction.mul_smul, sub_smul, ← he, add_sub_cancel_left, inv_smul_smul₀ hb]

/-- End-to-end square containment for a sphere hyperplane in the six-axis basis. -/
theorem Filtration.signed_square (F : Filtration G B) (H : Subgroup G) (e₂ : 2 ≤ F.e)
    (hp : 5 < p) (v : Basis Axis K (V B)) (t : B) (C : Matrix Axis Axis K)
    (nonscalar : ∀ a : K, t ≠ algebraMap K B a)
    (diag : ∀ i, C i i = 0) (off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (sq : C * C = (5 : K) • (1 : Matrix Axis Axis K))
    (rot : AxisSymmetry v t C ∨ axisMatrix v t = C) (f : V B →ₗ[K] K) (s : Finset Axis)
    (hz : ∀ i ∉ s, f (v i) = 0) (hs : ∀ i ∈ s, f (v i) = 1 ∨ f (v i) = -1)
    (size : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 5)
    (first : ∀ x, f x = 0 → F.Hit H 1 x) : F.P 2 ≤ H := by
  have two : (2 : K) ≠ 0 := by
    intro h
    have := cast_below (K := K) hp (a := 2) (b := 0) (by decide) (by decide)
      (by simpa using h)
    omega
  have hδ : 2 * algebraMap K B (2 : K)⁻¹ = 1 := by
    simpa [map_ofNat] using congrArg (algebraMap K B) (mul_inv_cancel₀ two)
  exact F.square H e₂ _ hδ f t (.inr (signed_mixed hp v t C nonscalar diag off sq rot f s
    hz hs size)) first

end Lifting
end FourteenCovers

import FourteenCovers.Lifting
import FourteenCovers.Residual
import FourteenCovers.Spheres
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# From a product of blocks to the sphere criterion at the square

The input on every nonicosahedral block is a fixed-letter estimate for the
three marked permutations. The group is taken before division by the common sign.
The input at the square consists of the two Riemann–Hurwitz formulas, the local
inequalities in SphereData, and the vertex images in the first-layer quotient.
The final theorem does not assume that the stabilizer contains any deep kernel.
-/

namespace FourteenCovers.AllLevels
open Finset Lifting Module

section Cycles

variable {n : ℕ}

/-- The reciprocal-period expression for the number of cycles. -/
noncomputable def cycles (t : Equiv.Perm (Fin n)) : ℚ :=
  ∑ x, 1 / (Function.minimalPeriod t x : ℚ)

def fixed (t : Equiv.Perm (Fin n)) (a : ℕ) : ℚ :=
  ∑ x, if (t ^ a) x = x then 1 else 0

def PowerBound (t : Equiv.Perm (Fin n)) (b : ℕ) (f : ℚ) : Prop :=
  ∀ a, 0 < a → a < b → fixed t a ≤ n * f

/-- Count multiples of the period in a window. The projected order need not be
a multiple of the period. -/
private theorem window (t : Equiv.Perm (Fin n)) (x : Fin n) {b : ℕ} (hb : 0 < b) :
    (b : ℚ) * (1 / (Function.minimalPeriod t x : ℚ)) ≤
      ∑ a ∈ range b, if (t ^ a) x = x then (1 : ℚ) else 0 := by
  let l := Function.minimalPeriod t x
  have hd (a : ℕ) : l ∣ a ↔ (t ^ a) x = x := by
    unfold l
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]
    rfl
  have hl : 0 < l :=
    Nat.pos_of_dvd_of_pos ((hd (orderOf t)).mpr (by rw [pow_orderOf_eq_one]; rfl))
      (orderOf_pos t)
  let k := (b - 1) / l + 1
  have hbk : b ≤ l * k := by
    have := Nat.lt_mul_div_succ (b - 1) hl
    unfold k
    omega
  have hcard : k ≤ #{a ∈ range b | (t ^ a) x = x} := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i => l * i)
    · intro i hi
      have hi' : i ≤ (b - 1) / l := Nat.le_of_lt_succ (mem_range.mp hi)
      have := (Nat.mul_le_mul_left l hi').trans (Nat.mul_div_le (b - 1) l)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), (hd _).mp (dvd_mul_right l i)⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl h
  rw [sum_boole, mul_one_div, div_le_iff₀ (by exact_mod_cast hl : 0 < (l : ℚ)), mul_comm]
  exact_mod_cast hbk.trans (Nat.mul_le_mul_left l hcard)

/-- Keep the factor (b−1)/b. The equality case at residue size 25 needs it. -/
theorem cycles_bound {t : Equiv.Perm (Fin n)} {b : ℕ} {f : ℚ}
    (hb : 0 < b) (h : PowerBound t b f) :
    cycles t ≤ n * (1 / (b : ℚ) + (b-1 : ℚ) / b * f) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ hb'
  calc
    _ ≤ ∑ a ∈ range b, fixed t a := by
      unfold cycles fixed
      rw [mul_sum, sum_comm (s := range b)]
      exact sum_le_sum fun x _ => window t x hb
    _ ≤ ∑ a ∈ range b, ((if a = 0 then (n : ℚ) - n*f else 0) + n*f) := by
      apply sum_le_sum
      intro a ha
      by_cases h0 : a = 0
      · subst a; simp [fixed]
      · rw [if_neg h0, zero_add]
        exact h a (Nat.pos_of_ne_zero h0) (mem_range.mp ha)
    _ = _ := by
      simp [sum_add_distrib, hb]
      field_simp
      ring

end Cycles

variable {G R Q E I : Type*} [Group G] [Group R] [Group Q] [Group E]

/-- A marked action with origin stabilizer H and genus g. -/
structure Sheets (H : Subgroup G) (g : ℕ) where
  n : ℕ
  origin : Fin n
  action : G →* Equiv.Perm (Fin n)
  stabilizer : ∀ a, action a origin = origin ↔ a ∈ H
  transitive : ∀ x, ∃ a, action a origin = x
  x : G
  y : G
  z : G
  rh : 2 * (g : ℚ) - 2 = n - cycles (action x) - cycles (action y) - cycles (action z)

variable {H : Subgroup G} {g : ℕ}

/-- The fixed-fraction alternatives of §§16–17 on a moving block. -/
def Estimates (a : Sheets H g) : Prop :=
  ∃ (q : ℚ) (r : ℕ) (u v w : ℚ), 0 < r ∧ FixedBounds q r u v w ∧
    PowerBound (a.action a.x) 2 u ∧ PowerBound (a.action a.y) 3 v ∧
    PowerBound (a.action a.z) r w

theorem positive_of_estimates (a : Sheets H g) (bounds : Estimates a) : 0 < g := by
  obtain ⟨q,r,u,v,w,hr,hf,hu,hv,hw⟩ := bounds
  have hn := a.origin.pos
  apply moving_block_positive_genus hf hn
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (a.n : ℚ)), a.rh]
  have h₂ := cycles_bound (by decide) hu
  have h₃ := cycles_bound (by decide) hv
  have hᵣ := cycles_bound hr hw
  push_cast at h₂ h₃
  linarith only [h₂,h₃,hᵣ]

/-- For each nonicosahedral block, a moving letter triggers the fixed-point
bounds. At genus zero every such block acts trivially, even off the origin. -/
theorem killed (a : Sheets H g) (D : I → Subgroup G)
    (bounds : ∀ i, (∃ d ∈ D i, ∃ x, a.action d x ≠ x) → Estimates a)
    (sphere : g = 0) : ∀ i, D i ≤ a.action.ker := by
  intro i d hd
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  by_contra h
  have := positive_of_estimates a (bounds i ⟨d,hd,x,h⟩)
  omega

theorem killed_le (a : Sheets H g) (D : I → Subgroup G)
    (kill : ∀ i, D i ≤ a.action.ker) : ∀ i, D i ≤ H := by
  intro i d hd
  exact (a.stabilizer d).mp (by rw [MonoidHom.mem_ker.mp (kill i hd)]; rfl)


section Blocks

variable [Fintype I] {M : I → Type*} [∀ i, Group (M i)]

/-- Coordinate data before dividing by signs. π is the retained lift, ψ are the
other coordinates. Each D i realizes its whole projected image with identity
everywhere else. Such elements are what the supported-block argument supplies. -/
structure Blocks (D : I → Subgroup G) (π : G →* E) (ψ : ∀ i, G →* M i) : Prop where
  separate : ∀ x, π x = 1 → (∀ i, ψ i x = 1) → x = 1
  supported : ∀ i x, ∃ d ∈ D i, π d = 1 ∧ ψ i d = ψ i x ∧ ∀ j, j ≠ i → ψ j d = 1

variable {D : I → Subgroup G} {π : G →* E} {ψ : ∀ i, G →* M i}

/-- Eliminate ordinary coordinates one at a time, without assuming that H splits. -/
theorem Blocks.eliminate (blocks : Blocks D π ψ) (hd : ∀ i, D i ≤ H) : π.ker ≤ H := by
  classical
  have clear (S : Finset I) : ∀ x, π x = 1 → (∀ i ∉ S, ψ i x = 1) → x ∈ H := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx h
      rw [blocks.separate x hx (fun i => h i (by simp))]
      exact H.one_mem
    | @insert i S hi ih =>
      intro x hx h
      obtain ⟨d,hdi,hπ,hψ,hrest⟩ := blocks.supported i x
      have hh : d⁻¹ * x ∈ H := by
        apply ih _ (by rw [map_mul, map_inv, hπ, hx, inv_one, one_mul])
        intro j hj
        rw [map_mul, map_inv]
        by_cases hij : j = i
        · rw [hij,hψ,inv_mul_cancel]
        · rw [hrest j hij,h j (by simp [hij,hj]),inv_one,one_mul]
      simpa using H.mul_mem (hd i hdi) hh
  intro x hx
  exact clear univ x hx (fun i hi => (hi (mem_univ i)).elim)

/-- Correct the possible minus sign in the retained block. The correction need
not be the identity on the other blocks. -/
theorem Blocks.remove_sign (blocks : Blocks D π ψ) (hd : ∀ i, D i ≤ H)
    (ρ : G →* R) (Z : Subgroup G) (hz : Z ≤ H)
    (sign : ∀ x ∈ ρ.ker, ∃ z ∈ Z, π z = π x) : ρ.ker ≤ H := by
  intro x hx
  obtain ⟨z,hz',eq⟩ := sign x hx
  have h : z⁻¹*x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel]
  simpa using H.mul_mem (hz hz') (blocks.eliminate hd h)

/-- Without a retained block the only sphere stabilizer is the whole group. -/
theorem no_exception (blocks : Blocks D π ψ) (trivial : ∀ x, π x = 1)
    (a : Sheets H g) (bounds : ∀ i, (∃ d ∈ D i, ∃ x, a.action d x ≠ x) → Estimates a)
    (sphere : g = 0) : H = ⊤ := by
  apply top_unique
  intro x _
  exact blocks.eliminate (killed_le a D (killed a D bounds sphere)) (trivial x)

end Blocks

section Square
variable {K B U : Type*} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Passing to the square changes neither the leading coefficients of L nor
their attainability by actual elements of L. -/
theorem hit_square (F : Filtration R B) (e₂ : 2 ≤ F.e)
    (red : R →* Q) (ker : red.ker = F.P 2) (down : F.P 2 ≤ F.P 1)
    (L : Subgroup R) (x : V B) :
    F.Hit ((L.map red).comap red) 1 x ↔ F.Hit L 1 x := by
  constructor
  · rintro ⟨a,ha,ha',rfl⟩
    obtain ⟨b,hb,hb'⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp ha)
    have hba : b⁻¹*a ∈ F.P 2 := by
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,hb',inv_mul_cancel]
    have hb1 : b ∈ F.P 1 := by
      simpa using (F.P 1).mul_mem ha' ((F.P 1).inv_mem (down hba))
    have hz := (F.ker (i := 1) le_rfl e₂ (down hba)).mpr hba
    have hm := F.mul (i := 1) le_rfl e₂ hb1 (down hba)
    rw [mul_inv_cancel_left,hz,add_zero] at hm
    exact ⟨b,hb,hb1,hm.symm⟩
  · rintro ⟨a,ha,ha',eq⟩
    exact ⟨a,Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩),ha',eq⟩


variable {p : ℕ} [CharP K p]

private theorem small_ne (hp : 5 < p) {n : ℕ} (h : 0 < n) (h' : n ≤ 5) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact fun hd => (Nat.le_of_dvd h hd).not_gt (by omega)

private theorem odd_square (hp : 5 < p) (S : Finset Axis)
    (card : S.card = 3 ∨ S.card = 5) (g : Axis → K)
    (sign : ∀ i ∈ S, g i = 1 ∨ g i = -1) :
    (∑ i ∈ S, g i)^2 ≠ 5 := by
  classical
  let a := #{i ∈ S | g i = 1}
  have ha : a ≤ S.card := card_filter_le _ _
  have eq : ∑ i ∈ S, g i = 2 * (a : K) - S.card := by
    calc
      _ = ∑ i ∈ S, ((2 : K) * (if g i = 1 then 1 else 0) - 1) := by
        apply sum_congr rfl
        intro i hi
        rcases sign i hi with h | h
        · rw [if_pos h, h]; ring
        · split <;> first | (rename_i h'; rw [h']; ring) | (rw [h]; ring)
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp [a]
  have h4 : (4 : K) ≠ 0 := by
    simpa using small_ne (K := K) hp (n := 4) (by decide) (by decide)
  have h5 : (5 : K) ≠ 0 := by
    simpa using small_ne (K := K) hp (n := 5) (by decide) (by decide)
  have h1 : (1 : K) ≠ 5 := by
    intro h; apply h4; linear_combination -h
  have h9 : (9 : K) ≠ 5 := by
    intro h; apply h4; linear_combination h
  have h25 : (25 : K) ≠ 5 := by
    intro h; apply mul_ne_zero h4 h5; linear_combination h
  have vals : (2 * (a : K) - S.card)^2 = 1 ∨ (2 * (a : K) - S.card)^2 = 9 ∨
      (2 * (a : K) - S.card)^2 = 25 := by
    rcases card with h | h <;> rw [h] at ha ⊢ <;> interval_cases a <;> norm_num
  rw [eq]
  rcases vals with h | h | h
  · exact h.symm ▸ h1
  · exact h.symm ▸ h9
  · exact h.symm ▸ h25

/-- Axis data at the first layer. -/
structure Axes (K B : Type*) [Field K] [CommRing B] [Algebra K B] where
  v : Basis Axis K (V B)
  t : B
  C : Matrix Axis Axis K
  nonscalar : ∀ a : K, t ≠ algebraMap K B a
  diag : ∀ i, C i i = 0
  off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  sq : C * C = (5 : K) • (1 : Matrix Axis Axis K)
  rot : AxisSymmetry v t C ∨ axisMatrix v t = C

open Matrix

/-- The non-eigenvector test also works for support four or six. Thus the
lifting argument does not need the enumeration of the possible supports. -/
theorem Axes.mixed (ax : Axes K B) (hp : 5 < p) (f : V B →ₗ[K] K) (s : Finset Axis)
    (hz : ∀ i ∉ s, f (ax.v i) = 0) (hs : ∀ i ∈ s, f (ax.v i) = 1 ∨ f (ax.v i) = -1)
    (ne : s.Nonempty) : ¬ ∃ c : K, ∀ x, f (ax.t • x) = c * f x := by
  by_cases size : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 5
  · exact signed_mixed hp ax.v ax.t ax.C ax.nonscalar ax.diag ax.off ax.sq ax.rot f s hz hs size
  have h6 : s.card ≤ 6 := by simpa [Axis] using card_le_univ s
  obtain ⟨i,hi⟩ := ne
  have odd : (s.erase i).card = 3 ∨ (s.erase i).card = 5 := by
    rw [card_erase_of_mem hi]
    have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    omega
  rintro ⟨c,hc⟩
  let w := fun i => f (ax.v i)
  have he : axisMatrix ax.v ax.t *ᵥ w = c • w := by
    funext j
    have eq := congrArg f (ax.v.sum_repr (ax.t • ax.v j))
    rw [map_sum, hc] at eq
    simp_rw [f.map_smul, smul_eq_mul] at eq
    exact eq
  obtain ⟨a,b,hb,hm⟩ := matrix_form ax.v ax.t ax.C ax.nonscalar ax.diag ax.off ax.rot
  rw [hm, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at he
  let u := b⁻¹ * (c - a)
  have eig : ax.C *ᵥ w = u • w := by
    unfold u
    rw [MulAction.mul_smul, sub_smul, ← he, add_sub_cancel_left, inv_smul_smul₀ hb]
  have twice : (5 : K) • w = (u * u) • w := by
    calc
      _ = ax.C *ᵥ (ax.C *ᵥ w) := by rw [mulVec_mulVec, ax.sq, smul_mulVec, one_mulVec]
      _ = _ := by rw [eig, mulVec_smul, eig, smul_smul]
  let g := fun j => ax.C i j * w j
  have sign (j) (hj : j ∈ s.erase i) : g j = 1 ∨ g j = -1 := by
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    rcases ax.off i j hji.symm with h | h <;> rcases hs j hj with h' | h' <;>
      simp [g,w,h,h']
  apply odd_square hp _ odd g sign
  have row : ∑ j ∈ s.erase i, g j = u * w i := by
    have add := sum_erase_add _ g hi
    have gi : g i = 0 := by simp [g,ax.diag]
    rw [gi,add_zero] at add
    rw [add, sum_subset (subset_univ s) (fun j _ hj => by simp [g,w,hz j hj])]
    exact congrFun eig i
  have hh := congrFun twice i
  rw [row,pow_two]
  rcases hs i hi with h | h <;> simpa [w,h] using hh.symm


/-- The nonzero vertex images are constant on the b surviving orbits.
Only their image set and its cardinal bound enter the proof. -/
def VertexImages (ax : Axes K B) (π : V B →ₗ[K] U) (b : ℕ) : Prop :=
  ∃ A : Finset U, A.card ≤ b ∧ ∀ i, π (ax.v i) ≠ 0 →
    π (ax.v i) ∈ A ∧ -π (ax.v i) ∈ A

/-- Two surviving orbits yield one pair of opposite nonzero images. Identify
the rank-one quotient with the base field and normalize the pair to ±1. -/
theorem two_orbits (ax : Axes K B) (hp : 5 < p)
    (π : V B →ₗ[K] U) (hr : finrank K U = 1) (images : VertexImages ax π 2)
    (nz : ∃ i, π (ax.v i) ≠ 0) :
    ∃ f : V B →ₗ[K] K, (∀ x, f x = 0 ↔ π x = 0) ∧
      ¬ ∃ c : K, ∀ x, f (ax.t • x) = c * f x := by
  classical
  obtain ⟨i,hi⟩ := nz
  obtain ⟨A,hA,hv⟩ := images
  let e : U ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simpa using hr)
  let z := π (ax.v i)
  have he : e z ≠ 0 := (map_ne_zero_iff e e.injective).mpr hi
  have two : (2 : K) ≠ 0 := by
    simpa using small_ne (K := K) hp (n := 2) (by decide) (by decide)
  have diff : z ≠ -z := by
    intro eq
    apply mul_ne_zero two he
    rw [two_mul, ← map_add, show z + z = 0 from neg_eq_iff_add_eq_zero.mp eq.symm, map_zero]
  have sub : ({z,-z} : Finset U) ⊆ A := by
    intro y hy
    rcases mem_insert.mp hy with h | h
    · exact h.symm ▸ (hv i hi).1
    · exact (mem_singleton.mp h).symm ▸ (hv i hi).2
  have pair : ({z,-z} : Finset U) = A :=
    eq_of_subset_of_card_le sub (by simpa [diff] using hA)
  let f := (e z)⁻¹ • (e.toLinearMap.comp π)
  have zero (x) : f x = 0 ↔ π x = 0 := by
    simp [f, he, map_eq_zero_iff e e.injective]
  let s := univ.filter (fun j => π (ax.v j) ≠ 0)
  refine ⟨f,zero,ax.mixed hp f s ?_ ?_ ⟨i,by simp [s,hi]⟩⟩
  · intro j hj
    exact (zero _).mpr (by simpa [s] using hj)
  · intro j hj
    have mem := (hv j (mem_filter.mp hj).2).1
    rw [← pair, mem_insert, mem_singleton] at mem
    rcases mem with h | h <;> simp [f,h,he]

/-- At the square the quotient map records membership on P₁. The geometric
data are needed only when there is a nontrivial translation quotient. -/
structure SquareData (F : Filtration R B) (S : Subgroup R) (ax : Axes K B)
    (π : V B →ₗ[K] U) (p b d g : ℕ) where
  layer : ∀ x ∈ F.P 1, x ∈ S ↔ π (F.coeff 1 x) = 0
  images : VertexImages ax π b
  geometry : ¬ F.P 1 ≤ S → SphereData p (finrank K U) b d g

variable {F : Filtration R B} {S : Subgroup R} {ax : Axes K B}
  {π : V B →ₗ[K] U} {b d : ℕ}

omit [FiniteDimensional K U] [CharP K p] in
theorem SquareData.vertex (a : SquareData F S ax π p b d g) (nonres : ¬ F.P 1 ≤ S) :
    ∃ i, π (ax.v i) ≠ 0 := by
  by_contra! h
  apply nonres
  intro x hx
  apply (a.layer x hx).mpr
  rw [← ax.v.sum_repr (F.coeff 1 x),map_sum]
  exact sum_eq_zero fun j _ => by rw [π.map_smul,h,smul_zero]

/-- The sphere condition on the square forces rigidity for the original
stabilizer L. This proves containment, without choosing a lift of the hyperplane. -/
theorem square_rigid (F : Filtration R B) (e₂ : 2 ≤ F.e)
    (red : R →* Q) (ker : red.ker = F.P 2) (down : F.P 2 ≤ F.P 1)
    (full : ∀ x, F.Hit ⊤ 1 x) (L : Subgroup R) (hp : 5 < p)
    (a : SquareData F ((L.map red).comap red) ax π p b d g) (sphere : g = 0) :
    F.P 2 ≤ L ∧ (F.P 1 ≤ L ∨ (finrank K U = 1 ∧ b = 2)) := by
  let S := (L.map red).comap red
  have two : (2 : K) ≠ 0 := by
    simpa using small_ne (K := K) hp (n := 2) (by decide) (by decide)
  have hδ : 2 * algebraMap K B (2 : K)⁻¹ = 1 := by
    simpa [map_ofNat] using congrArg (algebraMap K B) (mul_inv_cancel₀ two)
  have pass := hit_square F e₂ red ker down L
  by_cases res : F.P 1 ≤ S
  · have h₂ : F.P 2 ≤ L := by
      apply F.square L e₂ _ hδ (0 : V B →ₗ[K] K) ax.t (.inl rfl)
      intro x _
      obtain ⟨y,_,hy,he⟩ := full x
      exact (pass x).mp ⟨y,res hy,hy,he⟩
    have eq : S = L := Subgroup.comap_map_eq_self (ker.symm ▸ h₂)
    exact ⟨h₂,.inl (eq ▸ res)⟩
  · have geom := a.geometry res
    have hb := geom.sphere_iff.mp sphere
    have hr := (geom.two_points hb).1
    obtain ⟨f,hf,hm⟩ := two_orbits ax hp π hr (hb ▸ a.images) (a.vertex res)
    refine ⟨F.square L e₂ _ hδ f ax.t (.inr hm) ?_,.inr ⟨hr,hb⟩⟩
    intro x hx
    obtain ⟨y,_,hy,he⟩ := full x
    exact (pass x).mp ⟨y,(a.layer y hy).mpr (he.symm ▸ (hf x).mp hx),hy,he⟩

end Square


/-- The nonnegative ramification term in Riemann–Hurwitz for inclusions. -/
def Tower (genus : Subgroup G → ℕ) : Prop :=
  ∀ L S, L ≤ S → ∃ d : ℕ, 0 < d ∧
    (d : ℤ) * (2 * (genus S : ℤ) - 2) ≤ 2 * (genus L : ℤ) - 2

theorem Tower.down {genus : Subgroup G → ℕ} (tower : Tower genus) {L S : Subgroup G}
    (h : L ≤ S) (sphere : genus L = 0) : genus S = 0 := by
  obtain ⟨d,hd,hg⟩ := tower L S h
  by_contra hn
  have : 0 ≤ (d : ℤ) * (2 * (genus S : ℤ) - 2) := mul_nonneg (by omega) (by omega)
  omega

/-- Triviality on the whole action, not merely at its origin, for any
normal subgroup inside a stabilizer. -/
theorem Sheets.kernel (a : Sheets H g) (f : G →* R) (sub : f.ker ≤ H) :
    f.ker ≤ a.action.ker := by
  intro u hu
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := a.transitive x
  have hc : y⁻¹ * u * y ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hu,mul_one,inv_mul_cancel]
  have eq := (a.stabilizer _).mpr (sub hc)
  have := congrArg (a.action y) eq
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
    map_mul,Equiv.Perm.mul_apply] at this
  exact this

section Classification

variable {K B U : Type*} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {p b d : ℕ} [CharP K p] [Fintype I]
  {M : I → Type*} [∀ i, Group (M i)]
  {D : I → Subgroup G} {π : G →* E} {ψ : ∀ i, G →* M i}
  {F : Filtration R B} {ax : Axes K B} {u : V B →ₗ[K] U}

/-- With the ordinary blocks discarded, containment of P₂ makes the
stabilizer exactly the pullback of its square-level projection. -/
theorem pullback (ρ : G →* R) (red : R →* Q) (ker : red.ker = F.P 2)
    (retained : ρ.ker ≤ H) (h₂ : F.P 2 ≤ H.map ρ) :
    (((H.map ρ).map red).comap red).comap ρ = H := by
  have sub : red.ker ≤ H.map ρ := by rw [ker]; exact h₂
  rw [Subgroup.comap_map_eq_self sub, Subgroup.comap_map_eq_self retained]

/-- At every simultaneous level, genus zero is equivalent to trivial action
of the ordinary blocks, containment of the square kernel in the projected
stabilizer, and the residual or rank-one two-orbit alternative.

The projection ρ retains the projective icosahedral block. The map red is
its reduction to the square. S is computed from H before testing the genus.
The genus of the residual regular cover and the geometric input at S are
separate hypotheses. No genus bound at the original level is assumed. -/
theorem sphere_iff (genus : Subgroup G → ℕ) (tower : Tower genus)
    (a : Sheets H (genus H)) (blocks : Blocks D π ψ)
    (bounds : ∀ i, (∃ h ∈ D i, ∃ x, a.action h x ≠ x) → Estimates a)
    (ρ : G →* R) (Z : Subgroup G) (hz : Z ≤ H)
    (sign : ∀ x ∈ ρ.ker, ∃ z ∈ Z, π z = π x)
    (red : R →* Q) (ker : red.ker = F.P 2)
    (e₂ : 2 ≤ F.e) (down : F.P 2 ≤ F.P 1) (full : ∀ x, F.Hit ⊤ 1 x)
    (hp : 5 < p) (klein : genus ((F.P 1).comap ρ) = 0)
    (square : let S := ((H.map ρ).map red).comap red
              SquareData F S ax u p b d (genus (S.comap ρ))) :
    genus H = 0 ↔ (∀ i, D i ≤ a.action.ker) ∧ F.P 2 ≤ H.map ρ ∧
      (F.P 1 ≤ H.map ρ ∨ (finrank K U = 1 ∧ b = 2)) := by
  let L := H.map ρ
  let S := (L.map red).comap red
  have enlarge : L ≤ S := Subgroup.le_comap_map _ _
  have sup : H ≤ S.comap ρ :=
    (Subgroup.le_comap_map _ _).trans (Subgroup.comap_mono enlarge)
  constructor
  · intro hs
    exact ⟨killed a D bounds hs,
      square_rigid F e₂ red ker down full L hp square (tower.down sup hs)⟩
  rintro ⟨kill,h₂,which⟩
  have retain := blocks.remove_sign (killed_le a D kill) ρ Z hz sign
  have eq : S.comap ρ = H := pullback ρ red ker retain h₂
  rw [← eq]
  by_cases res : F.P 1 ≤ S
  · exact tower.down (Subgroup.comap_mono res) klein
  · rcases which with h | h
    · exact (res (h.trans enlarge)).elim
    exact (square.geometry res).sphere_iff.mpr h.2

/-- Once the ordinary blocks act trivially and the projected stabilizer
contains P₂, the entire permutation action factors through the square. -/
theorem factors (a : Sheets H g) (blocks : Blocks D π ψ)
    (ρ : G →* R) (Z : Subgroup G) (hz : Z ≤ H)
    (sign : ∀ x ∈ ρ.ker, ∃ z ∈ Z, π z = π x)
    (red : R →* Q) (ker : red.ker = F.P 2)
    (kill : ∀ i, D i ≤ a.action.ker) (h₂ : F.P 2 ≤ H.map ρ) :
    (red.comp ρ).ker ≤ a.action.ker := by
  apply a.kernel
  have retain := blocks.remove_sign (killed_le a D kill) ρ Z hz sign
  rw [← Subgroup.comap_map_eq_self retain]
  intro x hx
  exact h₂ (ker ▸ (show ρ x ∈ red.ker from hx))

end Classification

end FourteenCovers.AllLevels

import FourteenCovers.CosetTower
import FourteenCovers.Congruence

/-!
## The all-level criterion for coset actions

The two lifts r and t determine the middle generator uniquely after
normalizing the product to one. The residual quotient has genus zero
by its three periods alone. All genera and actions below are calculated
from the chosen subgroup and these two elements.
-/

namespace FourteenCovers.Coset
open AllLevels Lifting AxisMatrices Congruence Module
noncomputable section

variable {L : Type} [Group L]

/-- Normalize the product already in the group of lifts. -/
def triple (r t : L) : Fin 3 → L := ![r, r⁻¹ * t⁻¹, t]

theorem product (r t : L) : triple r t 0 * triple r t 1 * triple r t 2 = 1 := by
  change r * (r⁻¹ * t⁻¹) * t = 1
  simp

theorem generate (r t : L) (h : Subgroup.closure {r,t} = ⊤) :
    Subgroup.closure (Set.range (triple r t)) = ⊤ := by
  apply top_unique
  rw [← h]
  apply Subgroup.closure_mono
  rintro _ (rfl | h')
  · exact ⟨0,rfl⟩
  · exact ⟨2,(Set.mem_singleton_iff.mp h').symm⟩

private theorem middle {r t : L} (h : (r*t)^3 = 1) :
    (r⁻¹*t⁻¹)^3 = 1 := by
  have he : (t*r)^3 = 1 := by
    calc
      _ = r⁻¹ * (r*t)^3 * r := by simp [pow_succ, mul_assoc]
      _ = 1 := by rw [h]; simp
  rw [← mul_inv_rev, inv_pow, he, inv_one]

variable [Finite L]

theorem genus_zero_of_periods (H : Subgroup L) (t : Fin 3 → L)
    (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (h₂ : perm H (t 0) ^ 2 = 1) (h₃ : perm H (t 1) ^ 3 = 1)
    (h₅ : perm H (t 2) ^ 5 = 1) : genus t H = 0 := by
  have he := TriangularFiniteness.ProductAction.TheoremB.hurwitz (action H) t prod gen
  rw [TriangularFiniteness.ProductAction.Hurwitz, Fin.sum_univ_three] at he
  have h₀ := TriangularFiniteness.cycle_lower _ (by decide : 0 < 2) h₂
  have h₁ := TriangularFiniteness.cycle_lower _ (by decide : 0 < 3) h₃
  have ht := TriangularFiniteness.cycle_lower _ (by decide : 0 < 5) h₅
  have hpos : (0 : ℝ) < H.index := by exact_mod_cast (coset H 1).pos
  have : (genus t H : ℝ) < 1 := by
    change 2 * (genus t H : ℝ) - 2 = (H.index : ℝ) -
      (TriangularFiniteness.cycleCount (perm H (t 0)) +
       TriangularFiniteness.cycleCount (perm H (t 1)) +
       TriangularFiniteness.cycleCount (perm H (t 2))) at he
    push_cast at h₀ h₁ ht
    linarith
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast this))

/-- The input about ordinary blocks concerns only fixed-letter fractions
for the actual coset permutations. -/
def Test (H : Subgroup L) (t : Fin 3 → L) : Prop :=
  ∃ (q : ℚ) (r : ℕ) (u v w : ℚ), 0 < r ∧ FixedBounds q r u v w ∧
    PowerBound (perm H (t 0)) 2 u ∧ PowerBound (perm H (t 1)) 3 v ∧
    PowerBound (perm H (t 2)) r w

theorem test_of_motion {H K : Subgroup L} {t : Fin 3 → L}
    (b : ¬ K ≤ H.normalCore → Test H t)
    (move : ∃ h ∈ K, ∃ x, perm H h x ≠ x) : Test H t := by
  obtain ⟨h,hh,x,hx⟩ := move
  apply b
  rw [← perm_ker]
  exact fun hk => hx (by rw [MonoidHom.mem_ker.mp (hk hh)]; rfl)

theorem bounds_for_sheets {H K : Subgroup L} (t : Fin 3 → L)
    (prod : t 0 * t 1 * t 2 = 1) (gen : Subgroup.closure (Set.range t) = ⊤)
    (b : ¬ K ≤ H.normalCore → Test H t)
    (move : ∃ h ∈ K, ∃ x, (sheets H t prod gen).action h x ≠ x) :
    Estimates (sheets H t prod gen) := by
  change Test H t
  exact test_of_motion b move

variable {A B C E I U : Type*} [CommRing A] [CommRing B] [CommRing C] [Group E]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]
  (D : RingData A B) (M : L →* Mat A) (hd : ∀ a, (M a).det = 1)
  (T : Generators D (projective M hd) p)

/-- The base of the first layer is a sphere. This uses no numerical
fixed-point assumptions or genus hypothesis. -/
theorem klein (gen : Subgroup.closure {T.r,T.t} = ⊤) :
    genus (triple T.r T.t) ((level D (projective M hd) 1).comap (projective M hd).q) = 0 := by
  let P := projective M hd
  let H := (level D P 1).comap P.q
  haveI : H.Normal := (normal D P 1).comap P.q
  have hs : P.q (T.r^2) = 1 := (projective_sign M hd _).mpr (.inr T.square_r)
  have hk : (perm H).ker = H := (perm_ker H).trans H.normalCore_eq_self
  apply genus_zero_of_periods H _ (product _ _) (generate _ _ gen)
  · change perm H T.r ^ 2 = 1
    rw [← map_pow, ← MonoidHom.mem_ker, hk]
    exact Subgroup.mem_comap.mpr (hs.symm ▸ (level D P 1).one_mem)
  · change perm H (T.r⁻¹*T.t⁻¹) ^ 3 = 1
    rw [map_mul, map_inv, map_inv]
    apply middle
    rw [← map_mul, ← map_pow, ← MonoidHom.mem_ker, hk, Subgroup.mem_comap, map_pow]
    exact T.cube.symm ▸ (level D P 1).one_mem
  · change perm H T.t ^ 5 = 1
    rw [← map_pow, ← MonoidHom.mem_ker, hk, Subgroup.mem_comap, map_pow]
    exact (T.fifth_nonzero hs).1

variable [Fintype I] {N : I → Type*} [∀ i, Group (N i)] {K : I → Subgroup L}
  {π : L →* E} {ψ : ∀ i, L →* N i} {H : Subgroup L} [AddCommGroup U]
  [Module (ZMod p) U] [FiniteDimensional (ZMod p) U]
  {u : V B →ₗ[ZMod p] U} {b m : ℕ}

/-- The subgroup at the square, calculated before imposing any genus
condition on the original subgroup. -/
def squareSubgroup (f : A →+* C) (H : Subgroup L) :=
  ((H.map (projective M hd).q).map (reduction M f)).comap (reduction M f)

def axes : Axes (ZMod p) B :=
  letI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  (T.lift ((projective_sign M hd _).mpr (.inr T.square_r))).data.frame.axes

/-- The all-level criterion, with group-theoretic and square-level
inputs. The action kernel is precisely the ordinary normal core. -/
theorem sphere_iff (f : A →+* C) (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z)
    (gen : Subgroup.closure {T.r,T.t} = ⊤)
    (blocks : Blocks K π ψ) (bounds : ∀ i, ¬ K i ≤ H.normalCore → Test H (triple T.r T.t))
    (hπ : ∀ x, M x = 1 → π x = 1) (hs : T.r^2 ∈ H) (hp : 5 < p)
    (square : let P := projective M hd
              let S := squareSubgroup M hd f H
              SquareData (filtration D P) S (axes D M hd T) u p b m
                (genus (triple T.r T.t) (S.comap P.q))) :
    genus (triple T.r T.t) H = 0 ↔ (∀ i, K i ≤ H.normalCore) ∧
      level D (projective M hd) 2 ≤ H.map (projective M hd).q ∧
      (level D (projective M hd) 1 ≤ H.map (projective M hd).q ∨
        (finrank (ZMod p) U = 1 ∧ b = 2)) := by
  haveI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  have hg := generate _ _ gen
  have he := product T.r T.t
  rw [← perm_ker]
  exact Congruence.sphere_iff (H₀ := H) (u₀ := u) (b := b) (m := m)
    D M hd T f hf (genus (triple T.r T.t)) (tower _ he hg)
    (sheets H _ he hg) blocks (fun i => bounds_for_sheets _ he hg (bounds i))
    hπ hs hp (klein D M hd T gen) square

/-- When no block is retained the only coset action of genus zero is
the trivial action. -/
theorem no_exception (t : Fin 3 → L) (prod : t 0 * t 1 * t 2 = 1)
    (gen : Subgroup.closure (Set.range t) = ⊤)
    (blocks : Blocks K π ψ) (trivial : ∀ x, π x = 1)
    (bounds : ∀ i, ¬ K i ≤ H.normalCore → Test H t) :
    genus t H = 0 ↔ H = ⊤ := by
  constructor
  · exact AllLevels.no_exception blocks trivial (sheets H _ prod gen)
      (fun i => bounds_for_sheets _ prod gen (bounds i))
  · rintro rfl
    have hu (x : L) : perm (⊤ : Subgroup L) x = 1 := by
      rw [← MonoidHom.mem_ker, perm_ker, Subgroup.normalCore_eq_self]
      exact Subgroup.mem_top _
    exact genus_zero_of_periods _ _ prod gen (by rw [hu, one_pow])
      (by rw [hu, one_pow]) (by rw [hu, one_pow])

end
end FourteenCovers.Coset

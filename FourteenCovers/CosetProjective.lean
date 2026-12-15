import FourteenCovers.CosetCriterion
import FourteenCovers.CosetRotation

/-!
## The all-level test on the arithmetic projective group

The group at depth n acts on the left cosets of an arbitrary subgroup.
Project that subgroup by the marked map to the voltage model. The first
coefficient quotient, and therefore the signed orbit test, is calculated
on the subgroup itself.
-/

namespace FourteenCovers.Coset
open AllLevels Congruence CyclotomicSquare.Arithmetic Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

abbrev projAxes := axes (data hp hn) (pair hp hn).rep (pair hp hn).det (generators hp hn)
abbrev projTriple := triple (marked hp hn r) (marked hp hn t)
abbrev projSpace (H : Subgroup (GroupAt hp hn)) :=
  Survivors p (F hp hn) H (data hp hn).length
abbrev projQuotient (H : Subgroup (GroupAt hp hn)) :=
  quotient p (F hp hn) H (data hp hn).length
abbrev projSquare (H : Subgroup (GroupAt hp hn)) :=
  (H.map (squareMap hp hn)).comap (squareMap hp hn)

theorem projGen : Subgroup.closure (Set.range (projTriple hp hn)) = ⊤ :=
  generate _ _ (Residue.generated_map r t CyclotomicSquare.Arithmetic.generate
    (marked hp hn) (pair hp hn).realization.onto)

theorem projOrders :
    (marked hp hn r)^2 = 1 ∧ (marked hp hn (r⁻¹*t⁻¹))^3 = 1 ∧
      (marked hp hn t)^5 ∈ (F hp hn).P 1 := by
  refine ⟨?_,?_,((generators hp hn).fifth_nonzero (pair hp hn).sign).1⟩
  · rw [← map_pow]
    exact (pair hp hn).sign
  · rw [← mul_inv_rev, map_inv, inv_pow, map_mul]
    have h : (marked hp hn r * marked hp hn t)^3 = 1 := by
      rw [← map_mul]
      exact (generators hp hn).cube
    have e : (marked hp hn t * marked hp hn r)^3 = 1 := by
      calc
        _ = (marked hp hn r)⁻¹ * (marked hp hn r * marked hp hn t)^3 * marked hp hn r :=
          by simp [pow_succ, mul_assoc]
        _ = 1 := by rw [h]; simp
    rw [e, inv_one]

theorem projKlein :
    letI := finite_group hp hn
    genus (projTriple hp hn) ((F hp hn).P 1) = 0 := by
  letI := finite_group hp hn
  letI := rotation_normal hp hn
  obtain ⟨hr,hs,ht⟩ := projOrders hp hn
  rw [map_mul,map_inv,map_inv] at hs
  apply genus_zero_of_periods _ _ (product _ _) (projGen hp hn)
  · rw [← map_pow, show (projTriple hp hn 0)^2 = 1 from hr,map_one]
  · rw [← map_pow, show (projTriple hp hn 1)^3 = 1 from hs,map_one]
  · rw [← map_pow, ← MonoidHom.mem_ker,perm_ker,Subgroup.normalCore_eq_self]
    exact ht

variable {Rot J : Type*} [Group Rot] [IsSimpleGroup Rot] [Finite Rot] [Group J] [Finite J]
  {q : RotationImage Rot J} {H : Subgroup (GroupAt hp hn)}
  {ρ : J →* Module.End (ZMod p) (projSpace hp hn H)}
  (s : SignedAction q ρ (projAxes hp hn) (projQuotient hp hn H))

abbrev ProjDiagram :=
  letI := finite_group hp hn
  Diagram s (projTriple hp hn) (action ((F hp hn).P 1)) (action (projSquare hp hn H))

/-- The projective statement needs no ordinary-block hypotheses.
The diagram is required only if some translation survives. -/
theorem projective_iff (faith : Function.Injective ρ)
    (geom : projQuotient hp hn H ≠ 0 → ProjDiagram hp hn s) :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 ↔
      (F hp hn).P 2 ≤ H ∧ ((F hp hn).P 1 ≤ H ∨ s.reachesAxes) := by
  letI := finite_group hp hn
  have hp' : 7 ≤ p := by
    have : p ≠ 6 := fun h => absurd (h ▸ (Fact.out : p.Prime) : Nat.Prime 6) (by decide)
    omega
  have size : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have down : (F hp hn).P 2 ≤ (F hp hn).P 1 :=
    Congruence.down (data hp hn) (pair hp hn).realization 1
  let a := Diagram.ofNonzero geom (F hp hn) (projSquare hp hn H) size hp' faith
    (product _ _) (projGen hp hn) (projKlein hp hn)
    (square_layer p (F hp hn) (data hp hn).length H (squareMap hp hn)
      (squareMap_ker hp hn) down)
  have tw := tower (projTriple hp hn) (product _ _) (projGen hp hn)
  rw [← s.two_iff ((data hp hn).two p)]
  constructor
  · intro hs
    have hsq := tw.down (Subgroup.le_comap_map (squareMap hp hn) H) hs
    obtain ⟨u,v⟩ := square_rigid (F hp hn) (data hp hn).length (squareMap hp hn)
      (squareMap_ker hp hn) down ((generators hp hn).full (pair hp hn).sign le_rfl
        (data hp hn).length) H hp a hsq
    exact ⟨u,v.imp_right And.right⟩
  · rintro ⟨h₂,h | h⟩
    · exact tw.down h (projKlein hp hn)
    have he : projSquare hp hn H = H := Subgroup.comap_map_eq_self
      (by rw [squareMap_ker hp hn]; exact h₂)
    rw [← he]
    by_cases hr : (F hp hn).P 1 ≤ projSquare hp hn H
    · exact tw.down hr (projKlein hp hn)
    exact (a.geometry hr).sphere_iff.mpr h

end
end FourteenCovers.Coset

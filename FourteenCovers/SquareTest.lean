import FourteenCovers.Supported

/-! A test on a single group, independent of the ideal of definition. -/
namespace FourteenCovers.Coset
open CyclotomicSquare CyclotomicSquare.Arithmetic
noncomputable section
attribute [local instance] rotation_normal

variable {p m : ℕ} [Fact p.Prime] (hp : 5 < p)
    (π : Letters →* Equiv.Perm (Fin m)) (x : Fin m)
    (L : Lifts p) {I : Ideal (RealOrder p)}

def passes (ψ : Voltage.monodromy p →* Equiv.Perm (Fin m)) : Prop :=
  let H := stab (ψ.comp (squareMap hp (le_refl 2))) x
  (F hp (le_refl 2)).P 1 ≤ H ∨ (signedAction hp (le_refl 2) H).reachesAxes

theorem square_iff (support : (p : RealOrder p) ∈ I.radical)
    (ok : respects L π I) (trans : ∀ y, ∃ g, π g x = y) :
    sphere π ↔ ∃ ψ : Voltage.monodromy p →* Equiv.Perm (Fin m),
      (∀ g, ψ (Arithmetic.action p g) = π g) ∧ passes hp x ψ := by
  have test (ψ : Voltage.monodromy p →* Equiv.Perm (Fin m))
      (eq : ∀ g, ψ (Arithmetic.action p g) = π g) :
      sphere π ↔ passes hp x ψ := by
    let φ := ψ.comp (squareMap hp (le_refl 2))
    have h : (F hp (le_refl 2)).P 2 ≤ stab φ x := by
      rw [← squareMap_ker hp (le_refl 2)]
      intro g hg
      change ψ (squareMap hp (le_refl 2) g) x = x
      rw [show squareMap hp (le_refl 2) g = 1 from hg,map_one]
      rfl
    exact (sphere_test x hp π (le_refl 2) φ eq trans).trans (and_iff_right h)
  constructor
  · intro h
    obtain ⟨ψ,hψ,_⟩ := universal x hp π L support ok trans h
    exact ⟨ψ,hψ,(test ψ hψ).mp h⟩
  · rintro ⟨ψ,hψ,h⟩
    exact (test ψ hψ).mpr h


include hp in
theorem period_dvd (support : (p : RealOrder p) ∈ I.radical)
    (ok : respects L π I) (trans : ∀ y, ∃ g, π g x = y) (h : sphere π) :
    orderOf (π t) ∣ 5*p := by
  obtain ⟨ψ,hψ,_⟩ := universal x hp π L support ok trans h
  have he : (Arithmetic.action p t).val = Voltage.T p := by
    change (Arithmetic.action p (letters [false])).val = _
    rw [action_word]
    simp [FlagTable.perm]
  have ht : Arithmetic.action p t ^ (5*p) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow,he,Voltage.full_power,Subgroup.coe_one]
  rw [← hψ,orderOf_dvd_iff_pow_eq_one,← map_pow,ht,map_one]

include hp in
theorem only_power (support : (p : RealOrder p) ∈ I.radical)
    (ok : respects L π I) (trans : ∀ y, ∃ g, π g x = y) (h : sphere π)
    {k : ℕ} (hk : 1 < k) (ord : orderOf (π t) = 5*k) : k = p := by
  have d := period_dvd hp π x L support ok trans h
  rw [ord,mul_dvd_mul_iff_left (by decide : (5 : ℕ) ≠ 0)] at d
  exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp d).resolve_left (by omega)

end
end FourteenCovers.Coset

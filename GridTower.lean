import GridTower.Planes
import GridTower.Cyclic
import GridTower.Carries
import GridTower.Simplicity
import GridTower.Transvections
import GridTower.Outer

/-!
# Eight cyclic automorphism towers

We first count automorphisms of a binary general linear group by separating
inner automorphisms and their translates by duality. This supplies the two
classical inputs in each dimension and closes the calculation in Cyclic.
-/

namespace GridTower
open Geometry

private noncomputable def twoCosets (q : ℕ) : G q ⊕ G q → MulAut (G q) :=
  Sum.elim MulAut.conj (fun f => (duality q)⁻¹ * MulAut.conj f)

private theorem distinct {q : ℕ} (hq : 3 ≤ q) (f g : G q) :
    MulAut.conj f ≠ (duality q)⁻¹ * MulAut.conj g := by
  intro he
  apply duality_outer hq (g * f⁻¹)
  have hc := congrArg (fun x => duality q * x) he
  dsimp only at hc
  rw [mul_inv_cancel_left] at hc
  rw [map_mul, map_inv, ← hc, mul_inv_cancel_right]

theorem binary_order {q : ℕ} (hq : 3 ≤ q) :
    Nat.card (MulAut (G q)) = 2 * Nat.card (G q) := by
  have hb : Function.Bijective (twoCosets q) := by
    constructor
    · rintro (f | f) (g | g) h
      · exact congrArg Sum.inl (innerGL_injective hq h)
      · exact (distinct hq f g h).elim
      · exact (distinct hq g f h.symm).elim
      · exact congrArg Sum.inr (innerGL_injective hq (mul_left_cancel
          (show (duality q)⁻¹ * MulAut.conj f = (duality q)⁻¹ * MulAut.conj g from h)))
    · intro e
      obtain ⟨f, he | he⟩ := outer_classification hq (stable hq) e
      · exact ⟨.inl f, he.symm⟩
      · exact ⟨.inr f, by change (duality q)⁻¹ * MulAut.conj f = e
                          rw [← he, inv_mul_cancel_left]⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_sum, two_mul]

/-- Simplicity and the automorphism order are proved for every q ≥ 3. -/
theorem binary_facts (q : ℕ) (hq : 3 ≤ q) : BinaryFacts q := by
  refine ⟨Simplicity.simple q hq, ?_⟩
  let e : MulAut (Units.E q) ≃* G q := MulAutMultiplicative (V q)
  rw [Nat.card_congr (MulAut.congr e).toEquiv, Nat.card_congr e.toEquiv, binary_order hq]

/-- Song's eight cyclic starts. The hypotheses on GL₃(2) and GL₄(2) are discharged. -/
theorem eight : Eight := eight_of_binary (binary_facts 3 le_rfl) (binary_facts 4 (by decide))

end GridTower

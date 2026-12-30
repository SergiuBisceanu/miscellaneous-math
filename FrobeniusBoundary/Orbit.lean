import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Character descent on an orbit of cosets

For a subgroup N acting on G/K and a character of N, the stabilizer
criterion is necessary and sufficient for a normalized equivariant phase
on the orbit of tK. Neither subgroup has to be normal. This is the
group-theoretic calculation on points, before any sheafification.
-/

namespace FrobeniusBoundary

variable {G A : Type*} [Group G] [CommGroup A] {N : Subgroup G}
    {K : Subgroup G} {t : G} {χ ψ : N →* A}

/-- The orbit map at the coset represented by t. -/
def orbitPoint (K : Subgroup G) (t : G) (n : N) : MulAction.orbit N (t : G ⧸ K) :=
  ⟨n • (t : G ⧸ K), MulAction.mem_orbit _ n⟩

theorem orbitPoint_surjective (N K : Subgroup G) (t : G) :
    Function.Surjective (orbitPoint (N := N) K t) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp hx
  exact ⟨n, Subtype.ext hn⟩

theorem orbitPoint_mul (K : Subgroup G) (t : G) (m n : N) :
    orbitPoint K t (m * n) = m • orbitPoint K t n :=
  Subtype.ext (mul_smul m n (t : G ⧸ K))

/-- The stabilizer inside N is the intersection with tKt⁻¹. -/
theorem orbit_stabilizer_iff (K : Subgroup G) (t : G) (n : N) :
    n • (t : G ⧸ K) = (t : G ⧸ K) ↔ t⁻¹ * (n : G) * t ∈ K := by
  rw [eq_comm]
  change (t : G ⧸ K) = ((n.val * t : G) : G ⧸ K) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

theorem orbitPoint_eq_iff (K : Subgroup G) (t : G) (m n : N) :
    orbitPoint K t m = orbitPoint K t n ↔ t⁻¹ * ((m⁻¹ * n : N) : G) * t ∈ K := by
  rw [Subtype.ext_iff]
  change ((m.val * t : G) : G ⧸ K) = ((n.val * t : G) : G ⧸ K) ↔ _
  simp only [QuotientGroup.eq, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]

/-- A phase normalized at tK and equivariant under left translation. -/
def OrbitPhase (χ : N →* A) (F : MulAction.orbit N (t : G ⧸ K) → A) : Prop :=
  F (orbitPoint K t (1 : N)) = 1 ∧ ∀ n : N, ∀ x, F (n • x) = χ n * F x

theorem orbitPhase_iff {F : MulAction.orbit N (t : G ⧸ K) → A} :
    OrbitPhase χ F ↔ ∀ n : N, F (orbitPoint K t n) = χ n := by
  constructor
  · rintro ⟨h1, he⟩ n
    simpa [← orbitPoint_mul, h1] using he n (orbitPoint K t (1 : N))
  · intro he
    refine ⟨(he 1).trans (map_one χ), ?_⟩
    intro m x
    obtain ⟨n, rfl⟩ := orbitPoint_surjective N K t x
    rw [← orbitPoint_mul, he, he, map_mul]

theorem OrbitPhase.unique {F H : MulAction.orbit N (t : G ⧸ K) → A}
    (hF : OrbitPhase χ F) (hH : OrbitPhase χ H) : F = H := by
  funext x
  obtain ⟨n, rfl⟩ := orbitPoint_surjective N K t x
  rw [orbitPhase_iff.mp hF, orbitPhase_iff.mp hH]

/-- Descent to the orbit is equivalent to triviality on N ∩ tKt⁻¹. -/
theorem orbit_descent_iff (K : Subgroup G) (t : G) (χ : N →* A) :
    (∃! F : MulAction.orbit N (t : G ⧸ K) → A, OrbitPhase χ F) ↔
      ∀ n : N, t⁻¹ * (n : G) * t ∈ K → χ n = 1 := by
  constructor
  · rintro ⟨F, hF, -⟩ n hn
    have he : orbitPoint K t n = orbitPoint K t (1 : N) := by
      apply Subtype.ext
      change n • (t : G ⧸ K) = (1 : N) • (t : G ⧸ K)
      rw [one_smul, orbit_stabilizer_iff]
      exact hn
    rw [← orbitPhase_iff.mp hF, he, hF.1]
  · intro ht
    obtain ⟨r, hr⟩ := (orbitPoint_surjective N K t).hasRightInverse
    have hF : OrbitPhase χ (fun x => χ (r x)) := by
      apply orbitPhase_iff.mpr
      intro n
      have h := ht _ ((orbitPoint_eq_iff K t _ n).mp (hr (orbitPoint K t n)))
      rw [map_mul, map_inv, inv_mul_eq_one] at h
      exact h
    exact ⟨_, hF, fun _ h => h.unique hF⟩

/-- At the identity coset the criterion reduces to triviality on N ∩ K. -/
theorem basic_orbit_descent_iff (K : Subgroup G) (χ : N →* A) :
    (∃! F : MulAction.orbit N ((1 : G) : G ⧸ K) → A, OrbitPhase χ F) ↔
      ∀ n : N, (n : G) ∈ K → χ n = 1 := by
  simpa using orbit_descent_iff K 1 χ

/-- Multiplication of characters commutes with normalized descent. -/
theorem OrbitPhase.mul {F H : MulAction.orbit N (t : G ⧸ K) → A}
    (hF : OrbitPhase χ F) (hH : OrbitPhase ψ H) :
    OrbitPhase (χ * ψ) (F * H) := by
  apply orbitPhase_iff.mpr
  intro n
  rw [Pi.mul_apply, orbitPhase_iff.mp hF, orbitPhase_iff.mp hH, MonoidHom.mul_apply]

/-- If t normalizes N via c, the translated orbit has the same descent
criterion as the basic orbit with the conjugated character. -/
theorem conjugate_orbit_descent_iff (K : Subgroup G) (t : G) (χ : N →* A)
    (c : N ≃* N) (hc : ∀ n : N, (c n : G) = t * (n : G) * t⁻¹) :
    (∃! F : MulAction.orbit N (t : G ⧸ K) → A, OrbitPhase χ F) ↔
    (∃! H : MulAction.orbit N ((1 : G) : G ⧸ K) → A,
      OrbitPhase (χ.comp c.toMonoidHom) H) := by
  rw [orbit_descent_iff, basic_orbit_descent_iff]
  have he (n : N) : t⁻¹ * (c n : G) * t = (n : G) := by rw [hc]; group
  constructor
  · intro h n hn
    exact h (c n) (by rwa [he])
  · intro h m hm
    obtain ⟨n, rfl⟩ := c.surjective m
    rw [he] at hm
    exact h n hm

/-- Left translation by t carries the basic orbit to the orbit through tK.
On representatives this sends nK to c(n)tK. -/
def translateOrbit (K : Subgroup G) (t : G) (c : N ≃* N)
    (hc : ∀ n : N, (c n : G) = t * (n : G) * t⁻¹)
    (x : MulAction.orbit N ((1 : G) : G ⧸ K)) :
    MulAction.orbit N (t : G ⧸ K) := by
  refine ⟨t • (x : G ⧸ K), ?_⟩
  obtain ⟨n, rfl⟩ := orbitPoint_surjective N K 1 x
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨c n, ?_⟩
  change (((c n : G) * t : G) : G ⧸ K) = ((t * ((n : G) * 1) : G) : G ⧸ K)
  rw [hc, mul_one, inv_mul_cancel_right]

theorem translateOrbit_point (K : Subgroup G) (t : G) (c : N ≃* N)
    (hc : ∀ n : N, (c n : G) = t * (n : G) * t⁻¹) (n : N) :
    translateOrbit K t c hc (orbitPoint K 1 n) = orbitPoint K t (c n) := by
  apply Subtype.ext
  change ((t * ((n : G) * 1) : G) : G ⧸ K) = (((c n : G) * t : G) : G ⧸ K)
  rw [hc, mul_one, inv_mul_cancel_right]

/-- Pulling a phase back along left translation conjugates its character. -/
theorem translateOrbit_phase_iff (c : N ≃* N)
    (hc : ∀ n : N, (c n : G) = t * (n : G) * t⁻¹)
    {F : MulAction.orbit N (t : G ⧸ K) → A} :
    OrbitPhase (χ.comp c.toMonoidHom) (F ∘ translateOrbit K t c hc) ↔ OrbitPhase χ F := by
  rw [orbitPhase_iff, orbitPhase_iff]
  simp only [Function.comp_apply, translateOrbit_point, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  constructor
  · intro h n
    obtain ⟨m, rfl⟩ := c.surjective n
    exact h m
  · exact fun h n => h (c n)

end FrobeniusBoundary

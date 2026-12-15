import FourteenCovers.Lifting
import Mathlib.GroupTheory.OrderOfElement

/-! The shorter power-map obstruction at the end of §17. -/
namespace FourteenCovers.Lifting.Filtration
variable {G B A : Type*} [Group G] [CommRing B] [CommGroup A]
  (F : Filtration G B)

/-- An abelian quotient of the principal group kills the whole second
layer and everything deeper. Fullness is needed only at the first layer. -/
theorem abelian_square (he : 2 ≤ F.e) (δ : B) (hδ : 2 * δ = 1)
    (full : ∀ x, F.Hit ⊤ 1 x) (χ : F.P 1 →* A) :
    F.P 2 ≤ χ.ker.map (F.P 1).subtype := by
  let H := χ.ker.map (F.P 1).subtype
  have sub : H ≤ F.P 1 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Subgroup.mem_map.mp hx
    exact y.property
  have br {i : ℕ} (hi : 1 ≤ i) (h : i+1 < F.e)
      (step : ∀ x, F.Hit (F.P 1) i x) (x y : V B) :
      F.Hit H (i+1) (bracket x y) := by
    obtain ⟨a,_,ha,rfl⟩ := full x
    obtain ⟨b,hb,hb',rfl⟩ := step y
    refine ⟨a * b * a⁻¹ * b⁻¹, ?_, F.comm hi h ha hb'⟩
    let u : F.P 1 := ⟨a,ha⟩
    let v : F.P 1 := ⟨b,hb⟩
    refine Subgroup.mem_map.mpr ⟨u*v*u⁻¹*v⁻¹, ?_, rfl⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_assoc]
  have next {i : ℕ} (hi : 1 ≤ i) (h : i+1 < F.e)
      (step : ∀ x, F.Hit (F.P 1) i x) (v : V B) : F.Hit H (i+1) v := by
    obtain ⟨a,b,c,d,rfl⟩ := sum_two δ hδ v
    exact F.hit_add H (by omega) h (br hi h step a b) (br hi h step c d)
  apply F.descend H he
  intro j hj h v
  induction j,hj using Nat.le_induction generalizing v with
  | base =>
    apply next (i := 1) le_rfl h _ v
    intro x
    obtain ⟨a,_,ha,e⟩ := full x
    exact ⟨a,ha,ha,e⟩
  | succ i hi ih =>
    apply next (by omega) h _ v
    intro x
    obtain ⟨a,ha,hb,e⟩ := ih (by omega) x
    exact ⟨a,sub ha,hb,e⟩

theorem pow_mem_square (he : 2 ≤ F.e) (p : ℕ) [CharP B p] (x : F.P 1) :
    (x : G)^p ∈ F.P 2 := by
  have power (n : ℕ) : F.coeff 1 ((x : G)^n) = n • F.coeff 1 x := by
    induction n with
    | zero =>
      have h := (F.ker le_rfl he ((F.P 1).one_mem)).mpr ((F.P 2).one_mem)
      simpa using h
    | succ n ih =>
      rw [pow_succ, F.mul le_rfl he ((F.P 1).pow_mem x.property n) x.property, ih, succ_nsmul]
  apply (F.ker le_rfl he ((F.P 1).pow_mem x.property p)).mp
  rw [power, ← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]

/-- For the cyclic cover above Klein's sphere, m is the order of the
image of a lift of a generator. If m > 1 then m = p at every depth. -/
theorem prime_obstruction (he : 2 ≤ F.e) (δ : B) (hδ : 2 * δ = 1)
    (full : ∀ x, F.Hit ⊤ 1 x) (p : ℕ) [CharP B p] (hp : Nat.Prime p)
    (χ : F.P 1 →* A) (x : F.P 1) (m : ℕ) (hm : 1 < m) (order : orderOf (χ x) = m) :
    m = p := by
  have h := F.abelian_square he δ hδ full χ (F.pow_mem_square he p x)
  obtain ⟨y,hy,eq⟩ := Subgroup.mem_map.mp h
  have eq' : y = x^p := Subtype.ext eq
  have hd : m ∣ p := by
    rw [← order, orderOf_dvd_iff_pow_eq_one, ← map_pow, ← eq']
    exact hy
  exact ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)

end FourteenCovers.Lifting.Filtration

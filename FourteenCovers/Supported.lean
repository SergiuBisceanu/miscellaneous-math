import FourteenCovers.CosetArithmetic

/-! Any marked action satisfying the word relations of an ideal
supported over p factors through a truncation. No condition on the
relative depths at the two split primes is needed. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic
open FlagTable
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p)
    {I : Ideal (RealOrder p)} (L : Lifts p)

include hp in
theorem cofinal (h : (p : RealOrder p) ∈ I.radical) :
    ∃ n : ℕ, 2 ≤ n ∧ (realPrime p).radical^n ≤ I := by
  have he : (realPrime p).radical ≤ I.radical :=
    (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).mpr h)).trans
      (le_of_eq (Ideal.radical_idem _))
  rw [radical_eq hp,Ideal.span_singleton_le_iff_mem] at he
  obtain ⟨k,hk⟩ := he
  refine ⟨k+2,by omega,?_⟩
  rw [radical_eq hp,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,pow_add]
  exact I.mul_mem_right _ hk

omit [Fact p.Prime] in
theorem part_mono {I J : Ideal (RealOrder p)} (h : I ≤ J) : L.part I ≤ L.part J := by
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨a,ha,w,rfl⟩
  exact L.term a (h ha) w

omit [Fact p.Prime] in
theorem signed_mono {I J : Ideal (RealOrder p)} (h : I ≤ J) (w : Word) :
    L.signed I (L.word w) → L.signed J (L.word w) :=
  Or.imp (fun e => part_mono L h e) (fun e => part_mono L h e)

theorem signed_at_depth_iff (hn : 2 ≤ n) (w : Word) :
    L.signed ((realPrime p).radical^n) (L.word w) ↔ marked hp hn (letters w) = 1 := by
  have last : (F hp hn).P n = ⊥ := (F hp hn).last
  rw [← scalar_iff_signed hp (by omega : 1 ≤ n) L w,level_test hp hn (by omega) le_rfl]
  change marked hp hn (letters w) ∈ (F hp hn).P n ↔ _
  rw [last,Subgroup.mem_bot]

variable {Y : Type} [Group Y] [Finite Y] (π : Letters →* Y)

/-- The signed congruence test suffices, even if the action kills
every scalar reduction as well. -/
def respects (I : Ideal (RealOrder p)) : Prop :=
  ∀ w : Word, L.signed I (L.word w) → π (letters w) = 1

theorem descent (support : (p : RealOrder p) ∈ I.radical) (ok : respects L π I) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (f : GroupAt hp hn →* Y), ∀ g, f (marked hp hn g) = π g := by
  obtain ⟨n,hn,le⟩ := cofinal hp support
  letI := finite_group hp hn
  have ker : (marked hp hn).ker ≤ π.ker := by
    intro g hg
    obtain ⟨w,hw⟩ := positive_word ((marked hp hn).prod π) g
    have eq : marked hp hn (letters w) = marked hp hn g := congrArg Prod.fst hw
    have he : π (letters w) = π g := congrArg Prod.snd hw
    rw [MonoidHom.mem_ker,← he]
    exact ok w (signed_mono L le w ((signed_at_depth_iff hp L hn w).mpr (eq.trans hg)))
  have sub : Congruence.signKernel (pair hp hn).rep ≤ π.ker := fun g hg =>
    ker (show marked hp hn g = 1 from (QuotientGroup.eq_one_iff _).mpr hg)
  exact ⟨n,hn,QuotientGroup.lift _ π sub,fun _ => rfl⟩

end
end FourteenCovers.CyclotomicSquare.Arithmetic

namespace FourteenCovers.Coset
open AllLevels CyclotomicSquare CyclotomicSquare.Arithmetic
noncomputable section
open scoped Classical

variable {G : Type} [Group G] [Finite G] {m : ℕ} (f : G →* Equiv.Perm (Fin m)) (x : Fin m)

def stab : Subgroup G where
  carrier := {g | f g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change f (a*b) x = x
    rw [map_mul,Equiv.Perm.mul_apply,show f b x = x from hb]
    exact ha
  inv_mem' := by
    intro g h
    change f g⁻¹ x = x
    rw [map_inv,Equiv.Perm.inv_eq_iff_eq]
    exact Eq.symm h

theorem cosets (trans : ∀ y, ∃ g, f g x = y) :
    ∃ e : Fin (stab f x).index ≃ Fin m, ∀ g z, e (perm (stab f x) g z) = f g (e z) := by
  let H := stab f x
  have same (a b : G) : coset H a = coset H b ↔ f a x = f b x := by
    rw [coset_eq]
    change f (a⁻¹*b) x = x ↔ _
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq,eq_comm]
  choose u hu using onto H
  let l := fun z => f (u z) x
  have eval (g : G) : l (coset H g) = f g x := (same _ _).mp (hu _)
  have bij : Function.Bijective l := by
    constructor
    · intro a b eq
      exact (hu a).symm.trans (((same _ _).mpr eq).trans (hu b))
    · intro y
      obtain ⟨g,rfl⟩ := trans y
      exact ⟨_,eval g⟩
  refine ⟨Equiv.ofBijective l bij,?_⟩
  intro g z
  obtain ⟨v,rfl⟩ := onto H z
  change l (perm H g (coset H v)) = f g (l (coset H v))
  rw [perm_coset,eval,eval,map_mul,Equiv.Perm.mul_apply]

theorem same_cycles {n : ℕ} (e : Fin n ≃ Fin m)
    (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin m))
    (h : ∀ z, e (a z) = b (e z)) : cycles a = cycles b := by
  unfold cycles
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  have he : Function.minimalPeriod a i = Function.minimalPeriod b (e i) := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    change (⇑a)^[k] i = i ↔ (⇑b)^[k] (e i) = e i
    rw [← e.injective.eq_iff (a := (⇑a)^[k] i), (Function.Semiconj.iterate_right h k i)]
  rw [he]

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p)
  (π : Letters →* Equiv.Perm (Fin m))

attribute [local instance] rotation_normal

def sphere : Prop := cycles (π r) + cycles (π (r⁻¹*t⁻¹)) + cycles (π t) = m + 2

theorem sphere_test (hn : 2 ≤ n) (φ : GroupAt hp hn →* Equiv.Perm (Fin m))
    (eq : ∀ g, φ (marked hp hn g) = π g) (trans : ∀ y, ∃ g, π g x = y) :
    sphere π ↔ (F hp hn).P 2 ≤ stab φ x ∧
      ((F hp hn).P 1 ≤ stab φ x ∨ (signedAction hp hn (stab φ x)).reachesAxes) := by
  letI := finite_group hp hn
  let H := stab φ x
  have ht (y) : ∃ g, φ g x = y := by
    obtain ⟨g,hg⟩ := trans y
    exact ⟨_,(congrArg (fun u : Equiv.Perm _ => u x) (eq g)).trans hg⟩
  obtain ⟨e,he⟩ := cosets φ x ht
  have card : H.index = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have cyc (g) : cycles (perm H (marked hp hn g)) = cycles (π g) :=
    same_cycles e _ _ (by rw [← eq]; exact he _)
  have hg := genus_formula (action H) (projTriple hp hn) (product _ _) (projGen hp hn)
  change 2 * (genus (projTriple hp hn) H : ℚ) - 2 = (H.index : ℚ) -
    cycles (perm H (marked hp hn r)) -
    cycles (perm H ((marked hp hn r)⁻¹ * (marked hp hn t)⁻¹)) -
    cycles (perm H (marked hp hn t)) at hg
  rw [← map_inv,← map_inv,← map_mul,cyc,cyc,cyc,card] at hg
  rw [← arithmetic_iff hp hn H]
  unfold sphere
  constructor
  · intro h
    exact_mod_cast (show (genus (projTriple hp hn) H : ℚ) = 0 by linarith)
  · intro h
    rw [h] at hg
    push_cast at hg
    linarith

variable (L : Lifts p) {I : Ideal (RealOrder p)}

/-- Start with a marked action at any ideal supported over p. The
quotient, its depth and the test for the stabilizer are all conclusions. -/
theorem supported_iff (support : (p : RealOrder p) ∈ I.radical)
    (ok : respects L π I) (trans : ∀ y, ∃ g, π g x = y) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (φ : GroupAt hp hn →* Equiv.Perm (Fin m)),
      (∀ g, φ (marked hp hn g) = π g) ∧
      (sphere π ↔ (F hp hn).P 2 ≤ stab φ x ∧
        ((F hp hn).P 1 ≤ stab φ x ∨ (signedAction hp hn (stab φ x)).reachesAxes)) := by
  obtain ⟨n,hn,φ,hφ⟩ := descent hp L π support ok
  exact ⟨n,hn,φ,hφ,sphere_test x hp π hn φ hφ trans⟩

include hp in
/-- The factor on the common Galois closure is unique, with all
markings fixed. The kernel inclusion holds on every letter. -/
theorem universal (support : (p : RealOrder p) ∈ I.radical)
    (ok : respects L π I) (trans : ∀ y, ∃ g, π g x = y) (h : sphere π) :
    ∃! ψ : Voltage.monodromy p →* Equiv.Perm (Fin m),
      ∀ g, ψ (Arithmetic.action p g) = π g := by
  obtain ⟨n,hn,φ,hφ,hH⟩ := supported_iff x hp π L support ok trans
  have inc : (squareMap hp hn).ker ≤ stab φ x := by rw [squareMap_ker]; exact (hH.mp h).1
  have sub : (Arithmetic.action p).ker ≤ π.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply Equiv.ext
    intro y
    obtain ⟨a,rfl⟩ := trans y
    have e : marked hp hn (a⁻¹*g*a) ∈ (squareMap hp hn).ker := by
      rw [MonoidHom.mem_ker,squareMap_marked,map_mul,map_mul,map_inv,
        show Arithmetic.action p g = 1 from hg,mul_one,inv_mul_cancel]
    have hfix : φ (marked hp hn (a⁻¹*g*a)) x = x := inc e
    rw [hφ,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at hfix
    exact hfix
  let e := QuotientGroup.quotientKerEquivOfSurjective (Arithmetic.action p) (action_onto p)
  let f := QuotientGroup.lift _ π sub
  let ψ := f.comp e.symm.toMonoidHom
  have he (g) : ψ (Arithmetic.action p g) = π g := by
    change f (e.symm (e (QuotientGroup.mk g))) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨ψ,he,?_⟩
  intro χ hχ
  apply MonoidHom.ext
  intro y
  obtain ⟨g,rfl⟩ := action_onto p y
  rw [hχ,he]

end
end FourteenCovers.Coset

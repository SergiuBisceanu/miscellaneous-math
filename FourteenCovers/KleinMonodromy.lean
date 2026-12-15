import FourteenCovers.KleinFlags
import FourteenCovers.KleinRoots

/-! Unlabelled branch permutations of the two polynomial fibres.
The turn induced by multiplication by a fifth root of unity permutes
at most two exceptional vertex cycles, so preserves each separately. -/
namespace FourteenCovers.Klein
open Cyclic CyclotomicSquare FlagTable
open scoped Classical
noncomputable section

variable {X : Type} (T : Equiv.Perm X)

def linked (x y : X) := ∃ k : ℕ, (T^k) x = y

theorem fixed_cycle (d : X → X) (comm : ∀ x, d (T x) = T (d x))
    (five : ∀ x, d (d (d (d (d x)))) = x) (period : T^5 = 1)
    (B : X → Prop) (stable : ∀ x, B x → B (d x))
    (two : ∀ x y z, B x → B y → B z → linked T x y ∨ linked T x z ∨ linked T y z)
    (x : X) (hx : B x) : ∃ k : Fin 5, d x = (T^k.val) x := by
  have move (n : ℕ) (u : X) : d ((T^n) u) = (T^n) (d u) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,comm,ih,Equiv.Perm.mul_apply]
  have e : linked T x (d x) := by
    rcases two x (d x) (d (d x)) hx (stable _ hx) (stable _ (stable _ hx)) with h|h|h
    · exact h
    · obtain ⟨k,hk⟩ := h
      have h₂ : (T^k) (d (d x)) = d (d (d (d x))) := by rw [← move,← move,hk]
      refine ⟨k+k+k,?_⟩
      rw [pow_add,pow_add,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hk,h₂,
        ← move,← move,h₂,five]
    · obtain ⟨k,hk⟩ := h
      rw [← move] at hk
      refine ⟨k,?_⟩
      have he := congrArg (fun z => d (d (d (d z)))) hk
      simpa only [five] using he
  obtain ⟨k,hk⟩ := e
  have he := congrArg (fun n : ℕ => T^n) (Nat.mod_add_div k 5)
  simp only [pow_add,pow_mul,period,one_pow,mul_one] at he
  exact ⟨⟨k%5,Nat.mod_lt _ (by decide)⟩,by change d x = (T^(k%5)) x; rw [he,hk]⟩

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {ζ ω t : K}
    (hζ : IsPrimitiveRoot ζ p) (hω : IsPrimitiveRoot ω 5)

/-- Branch permutations with their natural equivariance. The only
ramification information upstairs is the existence of an exceptional
vertex and the upper bound of two such vertex cycles. -/
structure Branches (t : K) (hζ : IsPrimitiveRoot ζ p) (hω : IsPrimitiveRoot ω 5) where
  base : Icosahedron (Roots 1 t)
  R : Equiv.Perm (Roots p t)
  S : Equiv.Perm (Roots p t)
  T : Equiv.Perm (Roots p t)
  first : ∀ x, power (R x) = base.R (power x)
  second : ∀ x, power (S x) = base.S (power x)
  third : ∀ x, power (T x) = base.T (power x)
  commute : letI := action (t := t) hζ
            ∀ (u : ZMod p) x, R (u +ᵥ x) = u +ᵥ R x ∧ S (u +ᵥ x) = u +ᵥ S x ∧
              T (u +ᵥ x) = u +ᵥ T x
  half : R^2 = 1
  cube : S^3 = 1
  product : R*S*T = 1
  deckR : ∀ y, rotate hω (base.R y) = base.R (rotate hω y)
  deckT : ∀ y, rotate hω (base.T y) = base.T (rotate hω y)
  ramifies : ∃ x, (T^5) x ≠ x
  stable : ∀ x, (T^5) x ≠ x → ∃ z, power z = rotate hω (power x) ∧ (T^5) z ≠ z
  two : ∀ x y z, (T^5) x ≠ x → (T^5) y ≠ y → (T^5) z ≠ z →
    linked base.T (power x) (power y) ∨ linked base.T (power x) (power z) ∨
    linked base.T (power y) (power z)

namespace Branches
variable {hζ hω} (B : Branches t hζ hω)

theorem invariant (x : Roots p t) (hx : (B.T^5) x ≠ x) :
    ∃ k : Fin 5, rotate hω (power x) = (B.base.T^k.val) (power x) := by
  have he (y : Roots 1 t) : rotate hω (rotate hω (rotate hω (rotate hω (rotate hω y)))) = y := by
    apply Subtype.ext
    change ω * (ω * (ω * (ω * (ω * y.val)))) = y.val
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← sq,← pow_succ,← pow_succ,
      ← pow_succ,hω.pow_eq_one,one_mul]
  let exceptional := fun y => ∃ z, power z = y ∧ (B.T^5) z ≠ z
  apply fixed_cycle B.base.T _ B.deckT he B.base.fifth exceptional _ _ _ ⟨x,rfl,hx⟩
  · rintro _ ⟨z,rfl,hz⟩
    exact B.stable z hz
  · rintro _ _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩
    exact B.two u v w hu hv hw

variable [CharZero K] [IsAlgClosed K]

theorem polar (ht : t ≠ 0) (ht' : t ≠ 1) :
    letI := action (t := t) hζ
    ∃ P : Polar p (Roots p t), P.R = B.R ∧ P.S = B.S ∧ P.T = B.T := by
  letI := action (t := t) hζ
  obtain ⟨x,hx⟩ := B.ramifies
  obtain ⟨e,he,ha,hb,hc⟩ := B.base.label (regular_count ht ht') (power x)
  let d := fun i => e.symm (rotate hω (e i))
  have da (i) : d (a i) = a (d i) := by
    apply e.injective
    simp only [d,e.apply_symm_apply,ha,B.deckR]
  have dc (i) : d (c i) = c (d i) := by
    apply e.injective
    simp only [d,e.apply_symm_apply,hc,B.deckT]
  have dn : d 0 ≠ 0 := by
    intro h
    exact free hω (e 0) (by rw [← e.apply_symm_apply (rotate hω (e 0))]; exact congrArg e h)
  have ih (k : ℕ) (i) : e ((c^k) i) = (B.base.T^k) (e i) := by
    induction k with
    | zero => rfl
    | succ k h => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hc,h]
  have hi (y : Roots p t) (hy : (B.T^5) y ≠ y) (i) (eq : e i = power y) :
      ∃ k : Fin 5, d i = (c^k.val) i := by
    obtain ⟨k,hk⟩ := B.invariant y hy
    refine ⟨k,e.injective ?_⟩
    simp only [d,e.apply_symm_apply,ih,eq,hk]
  have lift (u : Equiv.Perm (Roots p t)) (v : Equiv.Perm (Roots 1 t))
      (w : Equiv.Perm Voltage.Flag) (hu : ∀ z, power (u z) = v (power z))
      (hw : ∀ i, e (w i) = v (e i)) (z) :
      e.symm (power (u z)) = w (e.symm (power z)) := by
    apply e.injective
    rw [e.apply_symm_apply,hw,e.apply_symm_apply,hu]
  refine ⟨⟨fun z => e.symm (power z), e.symm.surjective.comp power_onto,
    fun u z => congrArg e.symm (deck hζ u z),
    fun y z hy => torsor hζ y z (e.symm.injective hy),B.R,B.S,B.T,
    lift _ _ _ B.first ha,lift _ _ _ B.second hb,lift _ _ _ B.third hc,
    fun u z => (B.commute u z).1,fun u z => (B.commute u z).2.1,
    fun u z => (B.commute u z).2.2,B.half,B.cube,B.product,?_,?_⟩,rfl,rfl,rfl⟩
  · intro y hy
    have eq : power x = power y := he.symm.trans (by rw [← hy,e.apply_symm_apply])
    obtain ⟨u,hu,_⟩ := torsor hζ y x eq.symm
    intro fix
    have hpow (k : ℕ) : (B.T^k) (u +ᵥ y) = u +ᵥ ((B.T^k) y) := by
      induction k with
      | zero => rfl
      | succ k h => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h,(B.commute _ _).2.2]
    apply hx
    rw [← hu,hpow,fix]
  · intro y hn hs
    by_contra hy
    obtain ⟨k,hk⟩ := hi y hy _ (e.apply_symm_apply _)
    exact only_poles d da dc dn (hi x hx _ he) _ hn hs k hk

theorem identify (ht : t ≠ 0) (ht' : t ≠ 1) (hp : 5 < p) :
    ∃ e : Voltage.Sheet p ≃ Roots p t, ∀ z,
      e (Voltage.R p z) = B.R (e z) ∧ e (Voltage.S p z) = B.S (e z) ∧
        e (Voltage.T p z) = B.T (e z) := by
  letI := action (t := t) hζ
  obtain ⟨P,hr,hs,hu⟩ := B.polar ht ht'
  obtain ⟨m⟩ := P.identify hp
  rw [← hr,← hs,← hu]
  exact ⟨m.e,fun z => ⟨m.half z,m.third z,m.fifth z⟩⟩

end Branches
end
end FourteenCovers.Klein

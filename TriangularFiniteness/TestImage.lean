import TriangularFiniteness.TruncatedAction

/-! The two obstructions in §5. A triangular cell counts the image
    without an order formula. Two commutators suffice at every prime. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Local MatrixTools

variable {R S : Type} [CommRing R] [CommRing S]

theorem Projective.scale_of_eq (A B : Linear S)
    (h : Projective.mk _ A = Projective.mk _ B) :
    ∃ u : Sˣ, A.val = scale (u : S) B.val := by
  obtain ⟨u,hu⟩ := (QuotientGroup.eq_iff_div_mem.mp h : A / B ∈ (Linear.scalar S).range)
  have he : A = Linear.scalar S u * B := by rw [hu,div_mul_cancel]
  exact ⟨u,by rw [he,Linear.scalar_mul]⟩

namespace TestImage

def rep (S : Type) [CommRing S] : SL S →* Projective S where
  toFun s := Projective.mk S (Linear.special s)
  map_one' := by rw [show Linear.special (1 : SL S) = 1 from Linear.inj rfl,map_one]
  map_mul' s t := by
    rw [show Linear.special (s*t) = Linear.special s * Linear.special t from Linear.inj rfl,
      map_mul]

def cell (a : Sˣ) (x y : S) := SL.U x * SL.D a⁻¹ * SL.L y

theorem entries (a : Sˣ) (x y : S) :
    (cell a x y).val = ⟨↑a⁻¹+x*(a : S)*y,x*(a : S),(a : S)*y,a⟩ := by
  change ((Mat.u x).mul (SL.D a⁻¹).val).mul (SL.L y).val = _
  simp [Mat.u,Mat.mul,SL.D,SL.L,SL.val]

theorem recover (a b : Sˣ) (x y z w : S)
    (h : rep S (cell a x y) = rep S (cell b z w)) :
    (a : S)^2 = (b : S)^2 ∧ x = z ∧ y = w := by
  obtain ⟨u,he⟩ := Projective.scale_of_eq (Linear.special (cell a x y))
    (Linear.special (cell b z w)) h
  change (cell a x y).val = scale (u : S) (cell b z w).val at he
  rw [entries,entries] at he
  simp only [scale,Mat.mk.injEq] at he
  obtain ⟨ha,hb,hc,hd⟩ := he
  have hx : x = z := by
    apply a.isUnit.mul_left_injective
    change x * (a : S) = z * (a : S)
    rw [hb,hd]
    ring
  have hy : y = w := by
    apply a.isUnit.mul_right_injective
    change (a : S) * y = (a : S) * w
    rw [hc,hd,mul_assoc]
  refine ⟨?_,hx,hy⟩
  subst z w
  have hi : (↑a⁻¹ : S) = (u : S)*↑b⁻¹ := by linear_combination ha - x*y*hd
  have hu : (u : S) ^ 2 = 1 := by
    calc
      _ = ((u : S) * (b : S)) * ((u : S) * ↑b⁻¹) := by
        rw [mul_mul_mul_comm]; simp [pow_two]
      _ = _ := by rw [← hd,← hi]; simp
  rw [hd,mul_pow,hu,one_mul]

/-- The projective image contains a full triangular cell for each
    distinct unit square used in the count. -/
theorem count [Finite S] (H : Subgroup (Projective S))
    (hu : ∀ x, rep S (SL.U x) ∈ H) (hl : ∀ y, rep S (SL.L y) ∈ H)
    {n : ℕ} (a : Fin n → Sˣ)
    (hd : ∀ i, rep S (SL.D (a i)⁻¹) ∈ H)
    (hi : Function.Injective (fun i => (a i : S)^2)) :
    n * Nat.card S ^ 2 ≤ Nat.card H := by
  let f (z : Fin n × S × S) : H := ⟨rep S (cell (a z.1) z.2.1 z.2.2),by
    rw [cell,map_mul,map_mul]
    exact H.mul_mem (H.mul_mem (hu _) (hd _)) (hl _)⟩
  have hf : Function.Injective f := by
    rintro ⟨i,x,y⟩ ⟨j,z,w⟩ he
    obtain ⟨he',rfl,rfl⟩ := recover (a i) (a j) x y z w (congrArg (fun u : H => u.val) he)
    rw [hi he']
  simpa only [Nat.card_prod,Nat.card_fin,sq] using Nat.card_le_card_of_injective f hf

def bracket {Q : Type} [Group Q] (x y : Q) : Q := x*y*x⁻¹*y⁻¹

private theorem comm (x : S) :
    (bracket (SL.U 1) (SL.L x)).val = ⟨1+x+x^2,-x,x^2,1-x⟩ := by
  change ((((Mat.u 1).mul (SL.L x).val).mul (Mat.u 1).adj).mul (SL.L x).val.adj) = _
  simp only [Mat.u,Mat.mul,SL.L,SL.val,Mat.adj,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- If the two commutators commute projectively, comparing the
    right-hand columns implies p(p²−1) = 0. -/
theorem obstruction (p : S) (hp : p*(p^2-1) ≠ 0) :
    let a := rep S (SL.U 1)
    let b := rep S (SL.L 1)
    let c := rep S (SL.L p)
    bracket a b * bracket a c ≠ bracket a c * bracket a b := by
  let H := bracket (SL.U 1) (SL.L (1 : S))
  let K := bracket (SL.U 1) (SL.L p)
  intro a b c h
  have he : rep S (H*K) = rep S (K*H) := by
    simpa only [H,K,bracket,map_mul,map_inv] using h
  obtain ⟨u,hu⟩ := Projective.scale_of_eq (Linear.special (H*K)) (Linear.special (K*H)) he
  change H.val.mul K.val = scale (u : S) (K.val.mul H.val) at hu
  simp only [H,K,comm,Mat.mul,scale,Mat.mk.injEq] at hu
  apply hp
  linear_combination (1+p+p^2) * hu.2.2.2 - p^2 * hu.2.1

end TestImage
end
end TriangularFiniteness.ProductAction

import TriangularFiniteness.ProjectiveProduct

/-! Count residual projections by means of their action on the projective
line. A projectivity fixing three distinct points is the identity. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset

variable {G J : Type} [Group G]

/-- A common projective line for the coordinates of a fixed residue size.
    The two action inputs about the special image are transitivity and
    the existence of an element fixing precisely one point. -/
structure Line (P : J → Place G) (q : ℕ) where
  Q : Type
  [group : Group Q]
  [finite : Fintype Q]
  act : Q →* Equiv.Perm (Fin (q+1))
  sharp : ∀ g x y z, x ≠ y → x ≠ z → y ≠ z →
    act g x = x → act g y = y → act g z = z → g = 1
  reduce : ∀ j, (P j).V.q = q → (P j).P →* Q
  trans : ∀ j h x y, ∃ s : SL (P j).R, act (reduce j h ((P j).cls s.val)) x = y
  unipotent : ∀ j h, ∃ (s : SL (P j).R) (x : Fin (q+1)),
    ∀ y, act (reduce j h ((P j).cls s.val)) y = y ↔ y = x

attribute [instance] Line.group Line.finite

namespace Line

variable {P : J → Place G} {q : ℕ} (L : Line P q)

private def triples (q : ℕ) :=
  Σ x : Fin (q+1), Σ y : ↥(univ.erase x), ↥((univ.erase x).erase y.val)

private instance (q : ℕ) : Fintype (triples q) := by unfold triples; infer_instance

private theorem triple_count (q : ℕ) : Fintype.card (triples q) = (q+1) * (q * (q-1)) := by
  unfold triples
  rw [Fintype.card_sigma]
  have h (x : Fin (q+1)) : (univ.erase x).card = q := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have hh (x : Fin (q+1)) (y : ↥(univ.erase x)) :
      Fintype.card ↥((univ.erase x).erase y.val) = q-1 := by
    rw [Fintype.card_coe,card_erase_of_mem y.property,h]
  simp only [Fintype.card_sigma,hh,sum_const,card_univ,Fintype.card_coe,h,
    Fintype.card_fin,smul_eq_mul]

theorem size (hq : 2 ≤ q) : Fintype.card L.Q ≤ q ^ 3 := by
  let a : Fin (q+1) := ⟨0,by omega⟩
  let b : Fin (q+1) := ⟨1,by omega⟩
  let c : Fin (q+1) := ⟨2,by omega⟩
  have ha : a ≠ b := by simp [a,b]
  have hb : a ≠ c := by simp [a,c]
  have hc : b ≠ c := by simp [b,c]
  let f (g : L.Q) : triples q :=
    ⟨L.act g a, ⟨L.act g b, by simp [ha.symm]⟩, ⟨L.act g c, by simp [hb.symm,hc.symm]⟩⟩
  have hinj : Function.Injective f := by
    intro g h he
    have eq (z) (hz : L.act g z = L.act h z) : L.act (h⁻¹*g) z = z := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, hz]; simp
    have h₁ : L.act g a = L.act h a := congrArg (fun x : triples q => x.1) he
    have h₂ : L.act g b = L.act h b := congrArg (fun x : triples q => x.2.1.val) he
    have h₃ : L.act g c = L.act h c := congrArg (fun x : triples q => x.2.2.val) he
    exact (inv_mul_eq_one.mp (L.sharp _ a b c ha hb hc (eq a h₁) (eq b h₂) (eq c h₃))).symm
  have h := Fintype.card_le_of_injective f hinj
  rw [triple_count] at h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2 + r - 1 = 1 + r by omega] at h
  exact h.trans (by nlinarith)

theorem centralizer (hq : 2 ≤ q) (j : J) (h : (P j).V.q = q) (g : L.Q)
    (comm : ∀ s : SL (P j).R, let x := L.reduce j h ((P j).cls s.val)
      g * x * g⁻¹ = x) : g = 1 := by
  let u := fun s : SL (P j).R => L.reduce j h ((P j).cls s.val)
  have he (s z) : L.act g (L.act (u s) z) = L.act (u s) (L.act g z) := by
    have hc : g * u s = u s * g := mul_inv_eq_iff_eq_mul.mp (comm s)
    rw [← Equiv.Perm.mul_apply,← map_mul,hc,map_mul,Equiv.Perm.mul_apply]
  obtain ⟨w,x,hx⟩ := L.unipotent j h
  have hg : L.act g x = x := (hx _).mp
    ((he w x).symm.trans (congrArg (L.act g) ((hx x).mpr rfl)))
  have hall (z) : L.act g z = z := by
    obtain ⟨s,rfl⟩ := L.trans j h x z
    exact (he s x).trans (congrArg _ hg)
  exact L.sharp g ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    (by simp) (by simp) (by simp) (hall _) (hall _) (hall _)

def residue (H : Full P) (hq : 2 ≤ q) : Residue H.coord q where
  P := L.Q
  size := L.size hq
  p j h := (L.reduce j h).comp (P j).proj
  support := by
    intro j h k hne s
    change L.reduce j h ((P j).proj (H.element k s)) = _
    rw [H.away _ _ _ hne,map_one]
  moves := by
    intro j h
    let x : Fin (q+1) := ⟨0,by omega⟩
    let y : Fin (q+1) := ⟨1,by omega⟩
    obtain ⟨s,hs⟩ := L.trans j h x y
    refine ⟨s,?_⟩
    change L.reduce j h ((P j).proj (H.element j s)) ≠ _
    rw [H.at_place]
    intro he
    rw [he,map_one] at hs
    exact (show x ≠ y by simp [x,y]) hs
  cent := by
    intro j h g hh
    apply L.centralizer hq j h
    intro s
    have hc := hh s
    change g * L.reduce j h ((P j).proj (H.element j s)) * g⁻¹ =
      L.reduce j h ((P j).proj (H.element j s)) at hc
    rw [H.at_place] at hc
    exact hc

end Line
end
end TriangularFiniteness.ProductAction

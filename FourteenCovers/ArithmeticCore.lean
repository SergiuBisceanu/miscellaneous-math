import FourteenCovers.ArithmeticSigns

/-!
The kernel of the coset action at every depth. Its translation part
is controlled by the intersection of the rotated subspaces. Once this
intersection vanishes, commutators with translations detect every
nonidentity rotation.
-/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting Coset Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
attribute [local instance] Coset.rotation_normal square_normal

/-- Faithfulness follows from simplicity and the explicit nonconstant
orbit of the twelve signed columns. -/
theorem faithful_ad : Function.Injective (ad hp hn) := by
  letI := rotation_simple hp hn
  rw [← MonoidHom.ker_eq_bot_iff]
  have h : (ad hp hn).ker.Normal := inferInstance
  rcases h.eq_bot_or_eq_top with h | h
  · exact h
  obtain ⟨j,hj⟩ := turn_transitive hp hn (0,false) (0,true)
  have he : ad hp hn j = 1 := MonoidHom.mem_ker.mp (by rw [h]; exact Subgroup.mem_top _)
  have e := turn_vector hp hn j (0,false)
  rw [hj,he,Module.End.one_apply] at e
  exact False.elim ((by decide : (⟨0,true⟩ : EndPoint) ≠ (0,false)) (vector_injective hp hn e))

variable (H : Subgroup (GroupAt hp hn))

theorem core_eq_square (hH : (F hp hn).P 2 ≤ H)
    (span : ∀ v, (∀ g : Rot hp hn, ad hp hn g v ∈ W hp hn H) → v = 0) :
    H.normalCore = (F hp hn).P 2 := by
  have vanish (x : GroupAt hp hn) (hx : x ∈ H.normalCore) (h : x ∈ (F hp hn).P 1) :
      x ∈ (F hp hn).P 2 := by
    apply ((F hp hn).ker le_rfl (data hp hn).length h).mp
    apply span
    intro g
    obtain ⟨a,rfl⟩ := onto_project hp hn g
    rw [ad_coeff hp hn _ _ h]
    exact ⟨_,hx a,(rotation_normal hp hn).conj_mem _ h a,rfl⟩
  refine le_antisymm ?_ (Subgroup.normal_le_normalCore.mpr hH)
  intro x hx
  apply vanish x hx
  rw [← project_eq_one]
  apply faithful_ad hp hn
  rw [map_one]
  apply LinearMap.ext
  intro v
  obtain ⟨y,_,hy,rfl⟩ := full hp hn v
  have hc := (rotation_normal hp hn).conj_mem y hy x
  rw [ad_coeff hp hn x y hy,Module.End.one_apply,eq_comm,Layer.same _ (data hp hn).length hy hc]
  apply vanish _ _ (((F hp hn).P 1).mul_mem (((F hp hn).P 1).inv_mem hy) hc)
  rw [← mul_assoc,← mul_assoc]
  exact H.normalCore.mul_mem (H.normalCore_normal.conj_mem' x hx y) (H.normalCore.inv_mem hx)

theorem sphere_core :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 →
    (∀ v, (∀ g : Rot hp hn, ad hp hn g v ∈ W hp hn H) → v = 0) →
      H.normalCore = (F hp hn).P 2 := by
  letI := finite_group hp hn
  intro hg
  exact core_eq_square hp hn H ((arithmetic_iff hp hn H).mp hg).1


/-- The rotation condition is necessary as well as sufficient. -/
theorem core_eq_square_iff (hH : (F hp hn).P 2 ≤ H) :
    H.normalCore = (F hp hn).P 2 ↔
      ∀ v, (∀ g : Rot hp hn, ad hp hn g v ∈ W hp hn H) → v = 0 := by
  refine ⟨?_,core_eq_square hp hn H hH⟩
  intro hc v hv
  obtain ⟨x,_,hx,rfl⟩ := full hp hn v
  apply ((F hp hn).ker le_rfl (data hp hn).length hx).mpr
  rw [← hc]
  intro y
  have he := hv (project hp hn y)
  rw [ad_coeff hp hn y x hx] at he
  exact (hit_iff _ _ (data hp hn).length hH _ ((rotation_normal hp hn).conj_mem x hx y)).mp he

/-- The faithful image of the coset action is the voltage monodromy
group. The equivalence remembers the image of every marked word. -/
def coreMonodromy (hc : H.normalCore = (F hp hn).P 2) :
    letI := finite_group hp hn
    (perm H).range ≃* Voltage.monodromy p := by
  letI := finite_group hp hn
  have he : (perm H).ker = (squareMap hp hn).ker := by
    rw [perm_ker,hc,squareMap_ker]
  exact (QuotientGroup.quotientKerEquivRange (perm H)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivOfSurjective (squareMap hp hn) (squareMap_onto hp hn)))

theorem coreMonodromy_apply (hc : H.normalCore = (F hp hn).P 2) (g : GroupAt hp hn) :
    letI := finite_group hp hn
    coreMonodromy hp hn H hc ((perm H).rangeRestrict g) = squareMap hp hn g := by
  letI := finite_group hp hn
  let e := QuotientGroup.quotientKerEquivRange (perm H)
  have he : e.symm ((perm H).rangeRestrict g) = QuotientGroup.mk' _ g :=
    e.symm_apply_eq.mpr rfl
  unfold coreMonodromy
  rw [MulEquiv.trans_apply,he]
  rfl

theorem core_order (hc : H.normalCore = (F hp hn).P 2) :
    letI := finite_group hp hn
    Nat.card (perm H).range = 60 * p^6 := by
  letI := finite_group hp hn
  classical
  rw [Nat.card_congr (coreMonodromy hp hn H hc).toEquiv,Nat.card_eq_fintype_card,
    Voltage.monodromy_order hp]

end
end FourteenCovers.CyclotomicSquare.Arithmetic

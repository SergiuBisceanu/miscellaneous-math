import FourteenCovers.ArithmeticSigned
import FourteenCovers.CosetProjective
import FourteenCovers.CosetInertia

/-!
## Classification at every arithmetic depth

The arithmetic quotient supplies the actual rotations, endpoint labels
and inertia generator. No assumption on H, its level, the three marked
permutations or the geometry of the intermediate quotients is needed.
-/

namespace FourteenCovers.Coset
open CyclotomicSquare.Arithmetic Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
  (H : Subgroup (GroupAt hp hn))
attribute [local instance] rotation_normal

theorem project_ker : (project hp hn).ker = (F hp hn).P 1 :=
  QuotientGroup.ker_mk' _

theorem square_split (a : GroupAt hp hn) (ha : a ∈ projSquare hp hn H) :
    ∃ h ∈ H, project hp hn h = project hp hn a := by
  obtain ⟨h,hh,eq⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp ha)
  have e : h⁻¹*a ∈ (F hp hn).P 2 := by
    rw [← squareMap_ker hp hn, MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]
  have e' : h⁻¹*a ∈ (project hp hn).ker := by
    rw [project_ker]
    exact Congruence.down (data hp hn) (pair hp hn).realization 1 e
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at e'
  exact ⟨h,hh,e'⟩

def arithmeticLayer :
    Layer (rotations hp hn H) (rho hp hn H) H (projSquare hp hn H) where
  α := project hp hn
  onto := onto_project hp hn
  J := rfl
  hs := Subgroup.le_comap_map _ _
  split := square_split hp hn H
  μ x := projV hp hn H ((F hp hn).coeff 1 x)
  full v := by
    obtain ⟨w,rfl⟩ := (W hp hn H).mkQ_surjective v
    obtain ⟨x,_,hx,he⟩ := full hp hn w
    exact ⟨x,by rw [project_ker]; exact hx,by rw [he]; rfl⟩
  add x hx y hy := by
    rw [project_ker] at hx hy
    rw [(F hp hn).mul le_rfl (data hp hn).length hx hy,map_add]
  ker x hx := by
    rw [project_ker] at hx
    exact square_layer p (F hp hn) (data hp hn).length H (squareMap hp hn)
      (squareMap_ker hp hn) (Congruence.down (data hp hn) (pair hp hn).realization 1) x hx
  equiv h hh j e x hx := by
    rw [project_ker] at hx
    rw [show j = projected hp hn H ⟨h,hh⟩ from Subtype.ext e]
    exact compatible hp hn H ⟨h,hh⟩ x hx

theorem arithmeticPeriods :
    (arithmeticLayer hp hn H).Periods (signedAction hp hn H) (projTriple hp hn) (0,false) where
  ord := (generators hp hn).order_residue (pair hp hn).sign _ (project_ker hp hn)
  fixes := fixed_t hp hn H
  two := (projOrders hp hn).1
  three := by
    have e := (projOrders hp hn).2.1
    rw [map_mul,map_inv,map_inv] at e
    exact e
  five := by
    change (marked hp hn t)^5 ∈ (project hp hn).ker
    rw [project_ker]
    exact (projOrders hp hn).2.2
  value g := by
    have e := inertia_value hp hn H g⁻¹
    rw [map_inv,(inv_inv g)] at e
    exact e.symm

def arithmeticDiagram : ProjDiagram hp hn (signedAction hp hn H) := by
  letI := finite_group hp hn
  have lift (c : ZMod p) : ∃ k : ℤ, (k : ZMod p) = c :=
    ⟨c.val,by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have e := (arithmeticPeriods hp hn H).diagram hp lift
  have hk : (arithmeticLayer hp hn H).α.ker = (F hp hn).P 1 := project_ker hp hn
  rw [hk] at e
  exact e

/-- At every truncation of the real cyclotomic order, a coset action
is spherical precisely if it is residual or it factors through the
square and the kernel orbit meets all the surviving axes. -/
theorem arithmetic_iff :
    letI := finite_group hp hn
    genus (projTriple hp hn) H = 0 ↔
      (F hp hn).P 2 ≤ H ∧ ((F hp hn).P 1 ≤ H ∨ (signedAction hp hn H).reachesAxes) := by
  letI := finite_group hp hn
  letI := rotation_simple hp hn
  exact projective_iff hp hn (signedAction hp hn H) (rho_faithful hp hn H)
    (fun _ => arithmeticDiagram hp hn H)

end
end FourteenCovers.Coset

import TriangularFiniteness.RetainedLines
import Mathlib.GroupTheory.Commutator.Basic

/-! The canonical block of §7 is the least normal subgroup visible
    at its residue. Commutators show both existence and perfectness. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Subgroup ProductAction

variable {G J ι : Type} [Group G] {Q : ι → Type} [∀ i, Group (Q i)]

namespace Residues
variable (B : Residues G Q) (i : ι)

def carrier : Subgroup G := sInf {N : Subgroup G | N.Normal ∧ B.visible N i}

theorem least {N : Subgroup G} (hn : N.Normal) (hv : B.visible N i) : B.carrier i ≤ N :=
  sInf_le (show N ∈ {N : Subgroup G | N.Normal ∧ B.visible N i} from ⟨hn,hv⟩)

instance normal_carrier : (B.carrier i).Normal := by
  constructor
  intro x hx g
  apply Subgroup.mem_sInf.mpr
  intro N hN
  exact hN.1.conj_mem _ (B.least i hN.1 hN.2 hx) _

theorem comm_visible {M N : Subgroup G} (hm : B.visible M i) (hn : N.Normal)
    (hv : B.visible N i) : B.visible ⁅M,N⁆ i := by
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨s,hs,h⟩ := B.moves i _ hx'
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (B.projects N hn i hv hs)
  refine ⟨_,commutator_mem_commutator hx hy,?_⟩
  change B.ρ i (x*y*x⁻¹*y⁻¹) ≠ 1
  simp only [map_mul,map_inv,he,ne_eq,mul_inv_eq_iff_eq_mul,one_mul]
  exact h

theorem carrier_visible [Finite G] : B.visible (B.carrier i) i := by
  have ex : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ B.visible N i ∧ Nat.card N = n := by
    obtain ⟨s,_,hn,_⟩ := B.involution i 1
    rw [mul_one] at hn
    obtain ⟨g,rfl⟩ := B.onto i s
    exact ⟨_,⊤,inferInstance,⟨g,mem_top _,hn⟩,rfl⟩
  obtain ⟨M,hn,hv,hc⟩ := Nat.find_spec ex
  haveI := hn
  have le : M ≤ B.carrier i := by
    apply le_sInf
    intro N hN
    haveI : N.Normal := hN.1
    have eq : ⁅M,N⁆ = M := by
      apply eq_of_le_of_card_ge (commutator_le_left _ _)
      rw [hc]
      exact Nat.find_min' ex ⟨_,inferInstance,B.comm_visible i hv hN.1 hN.2,rfl⟩
    exact eq ▸ commutator_le_right M N
  obtain ⟨x,hx,he⟩ := hv
  exact ⟨x,le hx,he⟩

theorem perfect [Finite G] : ⁅B.carrier i,B.carrier i⁆ = B.carrier i :=
  le_antisymm (commutator_le_left _ _) (B.least i inferInstance
    (B.comm_visible i (B.carrier_visible i) inferInstance (B.carrier_visible i)))

theorem away (k : ι) (hne : i ≠ k) : B.carrier i ≤ (B.ρ k).ker := by
  obtain ⟨g,hg,hk⟩ := B.separate i k hne
  exact B.least i inferInstance ⟨g,hk,hg⟩

end Residues

namespace Family
variable (F : Family G J)

def D (i : F.Block) := F.residues.carrier i

instance normal_D (i : F.Block) : (F.D i).Normal :=
  F.residues.normal_carrier _

variable [Fintype J]

theorem sees (j : J) : ∃ x ∈ F.D (F.block j), F.proj j x ≠ 1 := by
  letI := F.joint.finite
  exact (F.visible _ j).mp (F.residues.carrier_visible _)

theorem projects (i : F.Block) : (F.D i).map (F.ρ i) = (F.core i).S := by
  letI := F.joint.finite
  apply le_antisymm _ (F.residues.projects _ (F.normal_D i) i (F.residues.carrier_visible i))
  have h : F.D i ≤ (F.core i).S.comap (F.ρ i) := by
    unfold D
    rw [← F.residues.perfect i]
    apply commutator_le.mpr
    intro x _ y _
    change F.ρ i (x*y*x⁻¹*y⁻¹) ∈ (F.core i).S
    simpa only [TestImage.bracket,map_mul,map_inv] using (F.core i).abelian (F.ρ i x) (F.ρ i y)
  exact Subgroup.map_le_iff_le_comap.mpr h

end Family
end
end TriangularFiniteness.Reduction

namespace TriangularFiniteness.Reduction
open Subgroup ProductAction Local

variable {G J : Type} [Group G]

theorem Place.perfect_killed {ι : Type} {Q : ι → Type} [∀ i, Group (Q i)]
    {B : Residues G Q} (P : Place B) (N : Subgroup G) (perf : ⁅N,N⁆ = N)
    (proj : N ≤ (B.ρ P.block).ker) (x : G) (hx : x ∈ N) : P.raw x = 1 := by
  have first : N ≤ P.subgroup 1 := by
    rw [← perf]
    apply commutator_le.mpr
    intro a ha b _
    have ht : P.proj a = 1 :=
      (P.eq_one _).mpr (proj ha)
    obtain ⟨hb,hc,hd⟩ := (Adjoint.scalar (P.modπ a)).mp ht
    have hc' : P.modπ a * P.modπ b = P.modπ b * P.modπ a := by
      apply SL.inj
      change (P.modπ a).val.mul (P.modπ b).val = (P.modπ b).val.mul (P.modπ a).val
      simp [Mat.mul,hb,hc,hd,mul_comm]
    rw [P.first]
    change P.modπ (a*b*a⁻¹*b⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hc',mul_inv_cancel_right,mul_inv_cancel]
  have all (n : ℕ) (hn : 1 ≤ n) (he : n ≤ P.level.e) : N ≤ P.subgroup n := by
    induction n, hn using Nat.le_induction with
    | base => exact first
    | succ k hk ih =>
      have h := ih (by omega)
      rw [← perf]
      apply commutator_le.mpr
      intro a ha b hb
      let c : G := ⁅a,b⁆
      have hc : c ∈ N := perf ▸ (commutator_mem_commutator ha hb : c ∈ ⁅N,N⁆)
      have eq : c*(b*a)=a*b := by
        change a*b*a⁻¹*b⁻¹*(b*a)=a*b
        rw [← mul_assoc,inv_mul_cancel_right,inv_mul_cancel_right]
      have m (u : G) (hu : u ∈ N) (v : G) (hv : v ∈ N) :
          P.parameter.coeff k (P.raw (u*v)) =
            P.parameter.coeff k (P.raw u) + P.parameter.coeff k (P.raw v) := by
        rw [map_mul]
        exact P.parameter.coeff_mul hk he (h hu) (h hv)
      apply P.parameter.deeper hk he (h hc)
      have e := m c hc _ (N.mul_mem hb ha)
      rw [eq,m a ha b hb,m b hb a ha,add_comm (P.parameter.coeff k (P.raw a))] at e
      exact (add_eq_right.mp e.symm)
  exact P.last x (all _ P.level.positive le_rfl hx)

/-- At every other block the raw image vanishes. Perfection first
    removes scalar residues, then kills one additive layer at a time. -/
theorem Family.support [Fintype J] (F : Family G J) (i : F.Block) (j : J)
    (hne : i ≠ F.block j) (x : G) (hx : x ∈ F.D i) : F.raw j x = 1 := by
  letI := F.joint.finite
  exact (F.joint.P j).perfect_killed (F.D i) (F.residues.perfect i)
    (F.residues.away i (F.block j) hne) x hx

end TriangularFiniteness.Reduction

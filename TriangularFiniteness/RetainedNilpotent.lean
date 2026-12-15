import TriangularFiniteness.RetainedFamily
import Mathlib.GroupTheory.Nilpotent

/-! A projectively scalar group in the simultaneous raw image is
    nilpotent. Its lower central series enters each ordinary congruence
    layer at the corresponding depth. -/
namespace TriangularFiniteness.Reduction
open Subgroup ProductAction Local

variable {G J ι : Type} [Group G] {Q : ι → Type} [∀ i, Group (Q i)]
  {B : Residues G Q}

theorem Place.central_depth (P : Place B) (N : Subgroup G)
    (proj : N ≤ (B.ρ P.block).ker) (n : ℕ) (hn : 1 ≤ n) (he : n ≤ P.level.e) :
    lowerCentralSeries N n ≤ (P.subgroup n).comap N.subtype := by
  induction n, hn using Nat.le_induction with
  | base =>
    change ⁅(⊤ : Subgroup N),⊤⁆ ≤ _
    apply commutator_le.mpr
    intro a _ b _
    have ht : P.proj a = 1 := (P.eq_one _).mpr (proj a.property)
    obtain ⟨hb,hc,hd⟩ := (Adjoint.scalar (P.modπ a)).mp ht
    have hc' : P.modπ a * P.modπ b = P.modπ b * P.modπ a := by
      apply SL.inj
      change (P.modπ a).val.mul (P.modπ b).val = (P.modπ b).val.mul (P.modπ a).val
      simp [Mat.mul,hb,hc,hd,mul_comm]
    apply (P.first _).mpr
    change P.modπ (a.val*b.val*a.val⁻¹*b.val⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hc',mul_inv_cancel_right,mul_inv_cancel]
  | succ k hk ih =>
    have h := ih (by omega)
    change ⁅lowerCentralSeries N k,⊤⁆ ≤ _
    apply commutator_le.mpr
    intro a ha b _
    let c : N := ⁅a,b⁆
    let d := b*a*b⁻¹
    have hd := (lowerCentralSeries_normal k).conj_mem _ ha b
    have hc : c ∈ lowerCentralSeries N k :=
      commutator_le_left (lowerCentralSeries N k) ⊤ (commutator_mem_commutator ha (mem_top b))
    have ht : P.proj b = 1 := (P.eq_one _).mpr (proj b.property)
    have eq : P.raw c * P.raw d = P.raw a := by
      rw [← map_mul]
      change P.raw (a.val*b.val*a.val⁻¹*b.val⁻¹*(b.val*a.val*b.val⁻¹)) = _
      simp [mul_assoc]
    have e := P.parameter.coeff_mul hk he (h hc) (h hd)
    change P.parameter.coeff k (P.raw c * P.raw d) =
      P.parameter.coeff k (P.raw c) + P.parameter.coeff k (P.raw d) at e
    have ed : P.parameter.coeff k (P.raw d) = P.parameter.coeff k (P.raw a) := by
      change P.parameter.coeff k (P.raw (b.val*a.val*b.val⁻¹)) = _
      rw [map_mul,map_mul,map_inv,P.parameter.coeff_conj hk he (P.raw b) (x := P.raw a.val) (h ha)]
      exact Adjoint.id _ ht _
    rw [eq,ed] at e
    exact P.parameter.deeper hk he (h hc) (add_eq_right.mp e.symm)

namespace Family
variable (F : Family G J)

def kernel (i : F.Block) := F.D i ⊓ (F.ρ i).ker

instance kernel_normal (i : F.Block) : (F.kernel i).Normal := by
  unfold kernel
  infer_instance

instance nilpotent [Fintype J] (i : F.Block) : Group.IsNilpotent (F.kernel i) := by
  rw [nilpotent_iff_lowerCentralSeries]
  refine ⟨Finset.univ.sup (fun j => (F.level j).e),bot_unique ?_⟩
  intro x hx
  apply mem_bot.mpr
  apply Subtype.ext
  apply F.faithful
  intro j
  have hp : F.kernel i ≤ (F.residues.ρ (F.block j)).ker := by
    by_cases h : i = F.block j
    · subst i; exact inf_le_right
    exact inf_le_left.trans (F.residues.away i _ h)
  have he := (F.level j).positive
  have h := (F.joint.P j).central_depth _ hp _ he le_rfl
  exact (F.joint.P j).last _ (h (lowerCentralSeries_antitone
    (Finset.le_sup (f := fun j => (F.level j).e) (Finset.mem_univ j)) hx))

end Family
end TriangularFiniteness.Reduction

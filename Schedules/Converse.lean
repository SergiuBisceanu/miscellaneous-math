import Schedules.Weights
import Schedules.Space

/-!
# Necessity of numerability

Send each schedule to the vector of total volumes carrying each label.
On a fixed array the vector is a finite sum of monomials times coordinate
vectors. Deleting a zero slice leaves the vector unchanged, so the map
descends to the quotient. Restrict a fitting choice to the constant cubes
and pull back a subordinate partition from the positive coordinate cover.
-/

noncomputable section

open Set Function
open scoped Classical

namespace Schedules.Converse

variable {n : ℕ} {A X : Type}

private abbrev Volumes (A : Type) := lp (fun _ : A => ℝ) 1

private def basis (a : A) : Volumes A := lp.single 1 a 1

private theorem basis_apply (a b : A) : basis b a = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst b
    simp [basis]
  · simp [basis, h]

private theorem coordinate_pos_iff {I : Type} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (L : I → A) (a : A) :
    0 < (∑ i, w i • basis (L i)) a ↔ ∃ i, 0 < w i ∧ L i = a := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis_apply,
    mul_ite, mul_one, mul_zero]
  have h (i : I) (_ : i ∈ Finset.univ) : 0 ≤ if L i = a then w i else 0 := by
    split
    · exact hw i
    · exact le_rfl
  rw [Finset.sum_pos_iff_of_nonneg h]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  by_cases hi : L i = a <;> simp [hi]

private def vol (b : Box n) : ℝ := ∏ i, ((b i).2 - (b i).1)

private theorem vol_nonneg (r : Raw n A) (j : ∀ i, r.1.I i) :
    0 ≤ vol (box r j) :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((r.2.property i).1 (j i)).2.1

private theorem vol_zero (r : Raw n A) (j : ∀ i, r.1.I i)
    (hj : ¬ Positive (box r j)) : vol (box r j) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hj
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (sub_eq_zero.mpr (le_antisymm (not_lt.mp hi) ((r.2.property i).1 (j i)).2.1))

/-- The non-overlap condition precludes repeated positive boxes. -/
private theorem box_inj (r : Raw n A) {j k : ∀ i, r.1.I i}
    (hj : Positive (box r j)) (he : box r j = box r k) : j = k := by
  funext i
  by_contra hne
  have he' : r.2.val i (j i) = r.2.val i (k i) := congrFun he i
  have h := (r.2.property i).2.1 _ _ hne
  rw [← he', or_self] at h
  exact (hj i).not_ge h

private def pairs (r : Raw n A) : Finset (Box n × A) :=
  (Finset.univ.filter fun j => Positive (box r j)).image fun j => (box r j, r.1.label j)

private theorem coe_pairs (r : Raw n A) : (pairs r : Set (Box n × A)) = boxes r := by
  ext p
  simp [pairs, boxes]

private theorem parts_finite (s : Schedule n A) : (parts s).Finite := by
  refine Quotient.inductionOn s fun r => ?_
  change (boxes r).Finite
  rw [← coe_pairs]
  exact Finset.finite_toSet _

/-- Label volumes on the quotient, summing only the surviving boxes. -/
def volumes (s : Schedule n A) : lp (fun _ : A => ℝ) 1 :=
  ∑ p ∈ (parts_finite s).toFinset, vol p.1 • basis p.2

/-- On each fixed chart one may restore every collapsed box in this sum. -/
private theorem volumes_q (r : Raw n A) :
    volumes (q r) = ∑ j, vol (box r j) • basis (r.1.label j) := by
  have he : (parts_finite (q r)).toFinset = pairs r := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, coe_pairs]
    rfl
  unfold volumes
  rw [he, pairs, Finset.sum_image]
  · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j hj hn
    have hz : ¬ Positive (box r j) := fun h => hn (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [vol_zero r j hz, zero_smul]
  · intro j hj k _ heq
    exact box_inj r (Finset.mem_filter.mp hj).2 (Prod.mk.inj heq).1

theorem continuous_volumes : Continuous (@volumes n A) := by
  letI : Setoid (Raw n A) := deletion n A
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  change Continuous fun r : Raw n A => volumes (q r)
  simp_rw [volumes_q]
  refine continuous_sigma_iff.mpr fun S => ?_
  dsimp only [box, vol]
  refine continuous_finset_sum (f := fun (j : ∀ i, S.I i) (e : Chart S) =>
    (∏ i, ((e.val i (j i)).2 - (e.val i (j i)).1)) • basis (S.label j))
    _ fun j _ => ?_
  refine Continuous.smul ?_ continuous_const
  refine continuous_finset_prod (f := fun i (e : Chart S) =>
    (e.val i (j i)).2 - (e.val i (j i)).1) _ fun i _ => ?_
  have h : Continuous fun e : Chart S => e.val i (j i) :=
    (continuous_apply (j i)).comp ((continuous_apply i).comp continuous_subtype_val)
  exact h.snd.sub h.fst

theorem exists_positive (s : Schedule n A) : ∃ a, 0 < volumes s a := by
  refine Quotient.inductionOn s fun r => ?_
  change ∃ a, 0 < volumes (q r) a
  choose j hj using fun i => (r.2.property i).2.2 0
  refine ⟨r.1.label j, ?_⟩
  rw [volumes_q, coordinate_pos_iff _ (vol_nonneg r)]
  exact ⟨j, Finset.prod_pos fun i _ => sub_pos.mpr (hj i).1, rfl⟩

theorem mem_of_const {U : A → Set X} {x : X} {s : Schedule n A}
    (h : Fits U (fun _ => x) s) (a : A) (ha : 0 < volumes s a) : x ∈ U a := by
  revert h ha
  refine Quotient.inductionOn s fun r => ?_
  intro h ha
  change 0 < volumes (q r) a at ha
  rw [volumes_q, coordinate_pos_iff _ (vol_nonneg r)] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  have hp : Positive (box r j) := by
    by_contra hn
    exact hj.ne' (vol_zero r j hn)
  let t : Cube n := fun i =>
    ⟨(box r j i).1, ((r.2.property i).1 (j i)).1,
      (hp i).le.trans ((r.2.property i).1 (j i)).2.2⟩
  exact h _ _ ⟨j, hp, rfl⟩ t (fun i => ⟨le_rfl, (hp i).le⟩)

/-- A continuous fitting choice on all cubes forces numerability. -/
theorem necessary [TopologicalSpace X] {U : A → Set X} (h : C(Cube n, X) → Schedule n A)
    (hc : Continuous h) (hf : ∀ f : C(Cube n, X), Fits U f (h f)) :
    ∃ u : PartitionOfUnity A X univ, u.IsSubordinate U := by
  let k := h ∘ ContinuousMap.const (Cube n)
  have hk : Continuous k := hc.comp ContinuousMap.continuous_const'
  exact Weights.exists_of_lp (volumes ∘ k) (continuous_volumes.comp hk)
    (fun x => exists_positive (k x))
    (fun a x => mem_of_const (hf (ContinuousMap.const (Cube n) x)) a)

end Schedules.Converse

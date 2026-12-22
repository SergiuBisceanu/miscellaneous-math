import Clusters.Height

noncomputable section
namespace Clusters.Hull
open scoped Classical
open Finset

/-- All views have nonzero signed area on triples of distinct visible marks. -/
def General (z : Fin 8 → ℂ) : Prop :=
  Distinct z ∧ ∀ p i j k, i ≠ p → j ≠ p → k ≠ p → i ≠ j → i ≠ k → j ≠ k →
    turn (view z p i) (view z p j) (view z p k) ≠ 0

def degree (z : Fin 8 → ℂ) (p : Fin 8) : ℕ :=
  ∑ q, ∑ r, if edge (view z p) p q r then 1 else 0

def across (z : Fin 8 → ℂ) (h : Fin 8 → ℝ) (p q r : Fin 8) : ℕ :=
  if edge (view z p) p q r ∧ (h q < h p ∧ h p < h r ∨ h r < h p ∧ h p < h q)
  then 1 else 0

theorem turn_affine (a b x y z : ℂ) :
    turn (a*x+b) (a*y+b) (a*z+b) = Complex.normSq a * turn x y z := by
  simp only [turn, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

theorem edge_affine (f : Fin 8 → ℂ) (p q r : Fin 8) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    edge (fun i => a * f i + b) p q r ↔ edge f p q r := by
  simp only [edge, turn_affine, mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr ha)]

private theorem face_middle (z : Fin 8 → ℂ) (hz : Distinct z) (h : Fin 8 → ℝ)
    (hi : Function.Injective h) (p q r : Fin 8) :
    (if edge (view z p) p q r then 1 else 0 : ℕ) =
    across z h p q r + across z h q r p + across z h r p q := by
  unfold across
  rw [← edge_cycle z hz q r p, ← edge_cycle z hz p q r]
  by_cases he : edge (view z p) p q r
  · have a := hi.ne he.1
    have b := hi.ne he.2.1
    have c := hi.ne he.2.2.1
    simp only [he, if_true, true_and]
    rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
      rcases lt_or_gt_of_ne c with c | c <;>
        first | linarith | simp [a, b, c, not_lt_of_ge a.le, not_lt_of_ge b.le, not_lt_of_ge c.le]
  · simp [he]

private theorem count_middle (z : Fin 8 → ℂ) (hz : Distinct z) (h : Fin 8 → ℝ)
    (hi : Function.Injective h) :
    ∑ p, degree z p = 3 * ∑ p, ∑ q, ∑ r, across z h p q r := by
  have rot (f : Fin 8 → Fin 8 → Fin 8 → ℕ) :
      ∑ p, ∑ q, ∑ r, f q r p = ∑ p, ∑ q, ∑ r, f p q r := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [degree, face_middle z hz h hi, sum_add_distrib]
  rw [rot (across z h), rot (fun i j k => across z h k i j)]
  omega


private theorem count_at (z : Fin 8 → ℂ) (hz : General z) (h : Fin 8 → ℝ)
    (hi : Function.Injective h) (p m : Fin 8) (hl : h m < h p) (hr : h p < h 7)
    (a b : ℂ) (ha : a ≠ 0)
    (cut : ∀ i, i ≠ p → (a * view z p i + b).re ≠ 0 ∧
      ((a * view z p i + b).re < 0 ↔ h i < h p)) :
    ∑ q, ∑ r, across z h p q r = 2 := by
  let f := fun i => a * view z p i + b
  have pos (i : Fin 8) (hip : i ≠ p) : 0 < (f i).re ↔ h p < h i := by
    have H : (f i).re ≠ 0 := (cut i hip).1
    have ht : (f i).re < 0 ↔ h i < h p := (cut i hip).2
    exact (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm H))).trans
      ((not_lt.symm.trans (not_congr ht)).trans
        (not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left (hi.ne hip.symm)))))
  have hm : m ≠ p := ne_of_apply_ne h hl.ne
  have h7 : (7 : Fin 8) ≠ p := ne_of_apply_ne h hr.ne'
  have H := two f p (fun i e => (cut i e).1)
    ⟨m, hm, (cut m hm).2.mpr hl⟩ ⟨7, h7, (pos 7 h7).mpr hr⟩
    (by
      intro i j k ip jp kp ij ik jk
      unfold f
      rw [turn_affine]
      exact mul_ne_zero (Complex.normSq_pos.mpr ha).ne' (hz.2 p i j k ip jp kp ij ik jk))
  rw [← H, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  unfold across
  have hf : edge f p q r ↔ edge (view z p) p q r := edge_affine _ _ _ _ ha b
  by_cases e : edge (view z p) p q r
  · have nq : (f q).re < 0 ↔ h q < h p := (cut q e.1.symm).2
    have nr : (f r).re < 0 ↔ h r < h p := (cut r e.2.1.symm).2
    simp only [hf, e, true_and, mul_neg_iff, nq, nr, pos q e.1.symm, pos r e.2.1.symm]
    congr 1
    exact propext (or_comm.trans (or_congr and_comm Iff.rfl))
  · simp [hf, e]


/-- Each directed support in a view is an incident face. Count that face
once at its middle height, then restore its three incidences. -/
theorem sum_degrees (z : Fin 8 → ℂ) (hz : General z) : ∑ p, degree z p = 36 := by
  obtain ⟨h, hi, top, cut⟩ := exists_height hz.1
  obtain ⟨m, _, hm⟩ := exists_min_image univ h univ_nonempty
  have lower (i : Fin 8) : h m ≤ h i := hm i (mem_univ i)
  have upper (i : Fin 8) : h i ≤ h 7 := by
    by_cases he : i = 7
    · exact le_of_eq (congrArg _ he)
    · exact (top i he).le
  have hne : m ≠ 7 := by
    intro e
    have := lower 0
    rw [e] at this
    exact (top 0 (by decide)).not_ge this
  have part (p : Fin 8) :
      (∑ q, ∑ r, across z h p q r) + (if p = m then 2 else 0) +
        (if p = 7 then 2 else 0) = 2 := by
    by_cases pm : p = m
    · subst p
      have hn (i : Fin 8) := (lower i).not_gt
      simp [across, hn, hne]
    by_cases p7 : p = 7
    · subst p
      have hn (i : Fin 8) := (upper i).not_gt
      simp [across, hn, hne.symm]
    obtain ⟨a, b, ha, hc⟩ := cut p p7
    rw [if_neg pm, if_neg p7, add_zero, add_zero]
    exact count_at z hz h hi p m (lt_of_le_of_ne (lower p) (hi.ne (Ne.symm pm)))
      (top p p7) a b ha hc
  have total := sum_congr (s₁ := Finset.univ) rfl (fun p _ => part p)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at total
  rw [count_middle z hz.1 h hi]
  omega

theorem chart_degree (z w : Fin 8 → ℂ) (p : Fin 8) (e : Equiv.Perm (Fin 8)) (he : e p = 7)
    (a b : ℂ) (ha : a ≠ 0) (h : ∀ i, i ≠ p → w (e i) = a * view z p i + b) :
    degree z p = degree w 7 := by
  have change (q r : Fin 8) :
      edge (view z p) p q r ↔ edge (view w 7) 7 (e q) (e r) := by
    rw [← edge_affine _ _ _ _ ha b]
    have at7 : view w 7 = w := by ext i; simp [view]
    rw [at7, ← he]
    simp only [edge, ne_eq, e.injective.eq_iff]
    refine and_congr_right fun hpq => and_congr_right fun hpr =>
      and_congr_right fun _ => ?_
    constructor
    · intro H i hip hiq hir
      obtain ⟨j, rfl⟩ := e.surjective i
      have jp := mt (congrArg e) hip
      rw [h q (Ne.symm hpq), h r (Ne.symm hpr), h j jp]
      exact H j jp (mt (congrArg e) hiq) (mt (congrArg e) hir)
    · intro H i hip hiq hir
      rw [← h q (Ne.symm hpq), ← h r (Ne.symm hpr), ← h i hip]
      exact H (e i) (e.injective.ne hip) (e.injective.ne hiq) (e.injective.ne hir)
  unfold degree
  rw [← Equiv.sum_comp e (fun q => ∑ r, if edge (view w 7) 7 q r then (1:ℕ) else 0)]
  refine sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp e (fun r => if edge (view w 7) 7 (e q) r then (1:ℕ) else 0)]
  simp only [change]

end Clusters.Hull

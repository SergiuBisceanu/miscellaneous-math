import TriangularFiniteness.TheoremA

/-! The two slopes in the retained-order estimate. The constant 170
keeps the identity term of each Burnside sum separate. -/
namespace TriangularFiniteness.TheoremA
open Finset Retained Moving
noncomputable section

def hurwitzSignature (s : Fin 3 → ℕ) : Prop :=
  (∃ i, s i = 2) ∧ (∃ i, s i = 3) ∧ (∃ i, s i = 7)

theorem signature_gap (c : Cover) : 1/24 ≤ c.defect ∨
    (c.defect = 1/42 ∧ hurwitzSignature c.s) := by
  rcases defect_gap c.lower c.hyp with h|⟨h,pr⟩
  · left; unfold Cover.defect; linarith
  right
  refine ⟨by unfold Cover.defect; linarith,?_⟩
  let a := c.s 0
  let b := c.s 1
  let d := c.s 2
  rw [Fin.sum_univ_three] at h
  have ha : (0 : ℝ) < a := by exact_mod_cast (pr 0).pos
  have hb : (0 : ℝ) < b := by exact_mod_cast (pr 1).pos
  have hd : (0 : ℝ) < d := by exact_mod_cast (pr 2).pos
  change 1/(a : ℝ) + 1/(b : ℝ) + 1/(d : ℝ) = 41/42 at h
  have he : 42 * (a*b + b*d + a*d) = 41 * (a*b*d) := by
    have hh : (42 : ℝ) * (a*b + b*d + a*d) = 41 * (a*b*d) := by
      field_simp at h
      linarith
    exact_mod_cast hh
  have hit (k : ℕ) (hk : k.Prime) (h₁ : k ∣ 42) (h₂ : ¬ k ∣ 41) : ∃ i, c.s i = k := by
    have hv : k ∣ 41 * (a*b*d) := by rw [← he]; exact dvd_mul_of_dvd_left h₁ _
    have hl := (hk.dvd_mul.mp hv).resolve_left h₂
    have eq (i) (e : k ∣ c.s i) := ((Nat.prime_dvd_prime_iff_eq hk (pr i)).mp e).symm
    rcases hk.dvd_mul.mp hl with h'|h'
    · rcases hk.dvd_mul.mp h' with e|e
      · exact ⟨0,eq _ e⟩
      exact ⟨1,eq _ e⟩
    exact ⟨2,eq _ h'⟩
  exact ⟨hit 2 (by decide) (by decide) (by decide),hit 3 (by decide) (by decide) (by decide),
    hit 7 (by decide) (by decide) (by decide)⟩

theorem upper_slope {I : Type*} {C : I → Cover} (H : Inputs I C) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ (C i).n →
      ((C i).n : ℝ) ≤ (84+ε) * ((C i).g-1 : ℝ) ∧
        (¬hurwitzSignature (C i).s → ((C i).n : ℝ) ≤ (48+ε) * ((C i).g-1 : ℝ)) := by
  let δ (b : ℝ) := 2/b - 2/(b+ε)
  have pos (b : ℝ) (hb : 0 < b) : 0 < δ b :=
    sub_pos.mpr (div_lt_div_of_pos_left (by norm_num) hb (by linarith))
  obtain ⟨N,hN⟩ := Retained.asymptotic H (min (δ 84) (δ 48))
    (lt_min (pos 84 (by norm_num)) (pos 48 (by norm_num)))
  refine ⟨N,?_⟩
  intro i hi
  have hr := (abs_lt.mp (hN i hi)).2
  have hn : (0 : ℝ) < (C i).n := by exact_mod_cast (C i).pos
  have bound (b : ℝ) (hb : 0 < b) (hd : 2/b ≤ (C i).defect)
      (hh : (C i).defect - (C i).ratio < δ b) :
      ((C i).n : ℝ) ≤ (b+ε) * ((C i).g-1 : ℝ) := by
    unfold δ at hh
    have h : 2/(b+ε) ≤ (C i).ratio := by linarith
    rw [Cover.ratio,div_le_div_iff₀ (by positivity) hn] at h
    linarith
  refine ⟨bound 84 (by norm_num) (by linarith [defect_lower (C i)]) (lt_min_iff.mp hr).1,?_⟩
  intro h
  have hd := (signature_gap (C i)).resolve_right fun he => h he.2
  exact bound 48 (by norm_num) (by linarith) (lt_min_iff.mp hr).2


theorem weighted_cycles {n b : ℕ} (u : Equiv.Perm (Fin n)) (hb : 0 < b)
    (h : ∀ a, 0 < a → a < b → fixedCount u a ≤ 2) :
    cycleCount u ≤ 2 + ((n : ℝ)-2)*(1/(b : ℝ)) := by
  have pos : (0 : ℝ) < b := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ pos
  refine (cycles_le_average u hb).trans ?_
  calc
    _ ≤ ∑ a ∈ range b, ((if a = 0 then (n : ℝ)-2 else 0) + 2) := by
      apply sum_le_sum
      intro a ha
      by_cases hz : a = 0
      · subst a
        simp [fixedCount]
      · rw [if_neg hz,zero_add]
        exact h a (Nat.pos_of_ne_zero hz) (mem_range.mp ha)
    _ = _ := by
      simp [sum_add_distrib,hb]
      field_simp
      ring

/-- At the Hurwitz signature the degree differs from 84(g-1)
by at most 170, uniformly in the field of definition. -/
theorem line_bound (c : Cover) (hd : c.defect = 1/42)
    (h : ∀ i a, 0 < a → a < c.s i → fixedCount (c.t i) a ≤ 2) :
    84*c.g ≤ c.n + 84 ∧ c.n ≤ 84*c.g + 86 := by
  have pos (i) : 0 < c.s i := lt_of_lt_of_le (by decide : 0 < 2) (c.lower i)
  have hlo := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cycle_lower (c.t i) (pos i) (c.power i))
  have hhi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => weighted_cycles (c.t i) (pos i) (h i))
  have hs : (∑ i, 1/(c.s i : ℝ)) = 41/42 := by unfold Cover.defect at hd; linarith
  rw [← Finset.mul_sum,hs] at hlo
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,hs] at hhi
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hhi
  constructor
  · exact_mod_cast (show 84*(c.g : ℝ) ≤ c.n + 84 by linarith [c.rh])
  · exact_mod_cast (show (c.n : ℝ) ≤ 84*c.g + 86 by linarith [c.rh])

theorem projective_bound (c : Cover) (hd : c.defect = 1/42)
    {G : Type} [Group G] {q : ℕ} (L : ProjectiveLine G q)
    (t : Fin 3 → G) (order : ∀ i, orderOf (t i) = c.s i)
    (e : Fin c.n ≃ Fin (q+1)) (act : ∀ i x, e (c.t i x) = L.act (t i) (e x)) :
    84*c.g ≤ c.n + 84 ∧ c.n ≤ 84*c.g + 86 := by
  apply line_bound c hd
  intro i a ha hb
  have hn : t i ^ a ≠ 1 := by
    intro he
    have le := Nat.le_of_dvd ha (orderOf_dvd_iff_pow_eq_one.mpr he)
    rw [order] at le
    omega
  have h (x) : e ((c.t i ^ a) x) = L.act (t i ^ a) (e x) := by
    rw [map_pow,Equiv.Perm.coe_pow,Equiv.Perm.coe_pow]
    exact Function.Semiconj.iterate_right (act i) a x
  rw [fixedCount,Finset.sum_boole]
  have hl : (univ.filter fun x => (c.t i ^ a) x = x).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) (L.at_most_two hn)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [← h,(mem_filter.mp hx).2]⟩
  exact_mod_cast hl

theorem slopes {I : Type*} {G J : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (J i)]
    (A : ∀ i, Triple (G i) (J i))
    (data : ∀ i, (A i).arithmetic.LocalData)
    (fixed : FixedPlace.Presentations (fun i => (A i).arithmetic.cutoff) (fun i => (A i).cover))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ (A i).n →
      ((A i).n : ℝ) ≤ (84+ε) * ((A i).genus-1 : ℝ) ∧
        (¬hurwitzSignature (A i).s → ((A i).n : ℝ) ≤ (48+ε) * ((A i).genus-1 : ℝ)) :=
  upper_slope (Moving.inputs (fun i => (A i).model (data i)) fixed) ε he

end
end TriangularFiniteness.TheoremA

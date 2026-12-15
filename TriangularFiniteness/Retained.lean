import TriangularFiniteness.GlobalCycles

/-! Theorem A. Pass from moving blocks and fixed places to varying signatures,
using the actual three permutations. -/
namespace TriangularFiniteness.Retained
open Finset
noncomputable section

/-- A tuple of branch permutations, marked periods and Riemann–Hurwitz data. -/
structure Cover where
  n : ℕ
  g : ℕ
  pos : 0 < n
  s : Fin 3 → ℕ
  lower : ∀ i, 2 ≤ s i
  hyp : (∑ i, 1 / (s i : ℝ)) < 1
  t : Fin 3 → Equiv.Perm (Fin n)
  power : ∀ i, t i ^ s i = 1
  rh : 2 * (g : ℝ) - 2 = (n : ℝ) - ∑ i, cycleCount (t i)

def Cover.defect (c : Cover) := 1 - ∑ i, 1 / (c.s i : ℝ)
def Cover.ratio (c : Cover) := (2 * (c.g : ℝ) - 2) / c.n

theorem defect_lower (c : Cover) : 1/42 ≤ c.defect := by
  unfold Cover.defect
  rcases defect_gap c.lower c.hyp with h | ⟨h, _⟩ <;> linarith

def Rare (c : Cover) (ε : ℝ) (i : Fin 3) (a : ℕ) :=
  0 < a → a < c.s i → fixedCount (c.t i) a ≤ (c.n : ℝ) * ε

theorem cycle_squeeze (c : Cover) {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i a, Rare c ε i a) :
    0 ≤ c.defect - c.ratio ∧ c.defect - c.ratio ≤ 3 * ε := by
  have hn : (0 : ℝ) < c.n := by exact_mod_cast c.pos
  have hs (i) : 0 < c.s i := lt_of_lt_of_le (by decide : 0 < 2) (c.lower i)
  have hlo := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cycle_lower (c.t i) (hs i) (c.power i))
  have hhi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cycle_upper (c.t i) (hs i) he (h i))
  rw [← Finset.mul_sum] at hlo
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const] at hhi
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hhi
  unfold Cover.defect Cover.ratio
  rw [c.rh]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hn]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hn]
    linarith

/-- q is the largest moving large block size, or zero. The fixed-word bound
can depend on the entire signature, generator, exponent and block cutoff. -/
structure Inputs (I : Type*) (C : I → Cover) where
  q : I → ℕ
  moving : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ j, Q < q j → ∀ i a, Rare (C j) ε i a
  reduction : ∀ Q : ℕ, ∃ d k : ℕ, ∀ j, q j ≤ Q → d ≤ (C j).n → ∀ i, (C j).s i ≤ k
  fixed : ∀ Q : ℕ, ∀ s : Fin 3 → ℕ, ∀ i : Fin 3, ∀ a : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, ∀ j, q j ≤ Q → (C j).s = s → d ≤ (C j).n → Rare (C j) ε i a

variable {I : Type*} {C : I → Cover}

/-- Finite extraction of the signature and the exponent before invoking the fixed-place input. -/
theorem uniform_powers (H : Inputs I C) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ j, N ≤ (C j).n → ∀ i a, Rare (C j) ε i a := by
  obtain ⟨Q,hQ⟩ := H.moving ε he
  obtain ⟨d,k,hk⟩ := H.reduction Q
  let W := (Fin 3 → Fin (k+1)) × Fin 3 × Fin (k+1)
  have h (w : W) := H.fixed Q (fun i => (w.1 i).val) w.2.1 w.2.2.val ε he
  choose D hD using h
  refine ⟨max d (univ.sup D), fun j hj => ?_⟩
  rcases lt_or_ge Q (H.q j) with hm | hm
  · exact hQ j hm
  have hs := hk j hm ((le_max_left _ _).trans hj)
  intro i a ha hb
  let w : W := ⟨fun l => ⟨(C j).s l, Nat.lt_succ_of_le (hs l)⟩,
    i, ⟨a, Nat.lt_succ_of_le (hb.le.trans (hs i))⟩⟩
  have hDj : D w ≤ (C j).n :=
    (Finset.le_sup (f := D) (mem_univ w)).trans ((le_max_right _ _).trans hj)
  exact hD w j hm rfl hDj ha hb

theorem asymptotic (H : Inputs I C) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ j, N ≤ (C j).n → |(C j).defect - (C j).ratio| < ε := by
  obtain ⟨N,hN⟩ := uniform_powers H (ε / 4) (by linarith)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨lo,hi⟩ := cycle_squeeze _ (by linarith : 0 ≤ ε / 4) (hN j hj)
  rw [abs_of_nonneg lo]
  linarith

theorem degree_bound (H : Inputs I C) :
    ∃ N : ℕ, ∀ j, (C j).n ≤ max N (168 * (C j).g) := by
  obtain ⟨N,hN⟩ := asymptotic H (1/84) (by norm_num)
  refine ⟨N, fun j => ?_⟩
  by_cases hj : N ≤ (C j).n
  · have h := (abs_lt.mp (hN j hj)).2
    have r : 1/84 ≤ (C j).ratio := by linarith [defect_lower (C j)]
    unfold Cover.ratio at r
    rw [le_div_iff₀ (by exact_mod_cast (C j).pos : (0 : ℝ) < (C j).n)] at r
    apply le_max_of_le_right
    have : ((C j).n : ℝ) ≤ 168 * (C j).g := by linarith
    exact_mod_cast this
  · exact le_max_of_le_left (le_of_not_ge hj)

abbrev Labelled := Σ n : ℕ, Fin 3 → Equiv.Perm (Fin n)
def Cover.marking (c : Cover) : Labelled := ⟨c.n, c.t⟩

theorem finite_markings (H : Inputs I C) (g : ℕ) :
    Set.Finite {x : Labelled | ∃ j, (C j).g ≤ g ∧ (C j).marking = x} := by
  obtain ⟨N,hN⟩ := degree_bound H
  let d := max N (168 * g)
  let A := Σ n : Fin (d+1), Fin 3 → Equiv.Perm (Fin n.val)
  let forget : A → Labelled := fun x => ⟨x.1.val,x.2⟩
  apply (Set.finite_range forget).subset
  rintro _ ⟨j,hg,rfl⟩
  have hn : (C j).n ≤ d := (hN j).trans (max_le_max_left _ (Nat.mul_le_mul_left 168 hg))
  exact ⟨⟨⟨(C j).n,Nat.lt_succ_of_le hn⟩,(C j).t⟩,rfl⟩
end
end TriangularFiniteness.Retained

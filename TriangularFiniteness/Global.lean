import TriangularFiniteness.GlobalCycles
import TriangularFiniteness.GlobalOrbits

/-!
The global argument for Theorem B. The input describes the counts for a
tower of orbit quotients. The local group theory is represented by explicit
conditions on its steps. No independence of the permutations on distinct
fibres is required.
-/

open Finset Real
noncomputable section
namespace TriangularFiniteness

/-- An orbit of size m, with k fixed letters. The nontrivial local estimate
    is needed only if the power misses the local order. -/
def FibreBound (m k : ℕ) (miss : Prop) : Prop :=
  k ≤ m ∧ (miss → 0 < k → (m : ℝ) * ((k : ℝ) / m) ^ 5 ≤ 2 ^ 53)

/-- The residue projection has h = 0. For the depth-three projection it is
    enough that q ≤ 5 and h ≤ 2. -/
theorem fibreBound_of_local {m k q h : ℕ} {miss : Prop} (hk : k ≤ m)
    (depth : miss → h = 0 ∨ (q ≤ 5 ∧ h ≤ 2))
    (bound : miss → 0 < k →
      (m : ℝ) * ((k : ℝ) / m) ^ 5 ≤ 629856 * (q : ℝ) ^ (7 * h)) :
    FibreBound m k miss := by
  refine ⟨hk, fun hmiss hpos => (bound hmiss hpos).trans ?_⟩
  rcases depth hmiss with h0 | ⟨hq, hh⟩
  · rw [h0]; norm_num
  have hq' : (q : ℝ) ≤ 5 := by exact_mod_cast hq
  have hp : (q : ℝ) ^ (7 * h) ≤ (5 : ℝ) ^ 14 := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

/-- n and g are the degree and genus. There are d orbit quotients, leaving
    u letters. X counts fixed letters at each stage. The array of k's for
    one step counts fixed letters inside each fixed fibre. At steps too
    small to carry a hyperbolic triple, all three orders can be set to 1. -/
structure Tower where
  n : ℕ
  g : ℕ
  d : ℕ
  u : ℕ
  m : Fin d → ℕ
  q : Fin d → ℕ
  r : Fin 3 → Fin d → ℕ
  t : Fin 3 → Equiv.Perm (Fin n)
  X : Fin 3 → ℕ → ℕ → ℕ
  npos : 0 < n
  mpos : ∀ j, 0 < m j
  upos : 0 < u
  final_size : u ≤ 4
  degree : n = u * ∏ j, m j
  rh : 2 * (g : ℝ) - 2 = (n : ℝ) - ∑ i, cycleCount (t i)
  qpos : ∀ j, 0 < q j
  multiplicity : ∀ s : ℕ, #{j | q j = s} ≤ s ^ 3
  min_size : ∀ j, q j + 1 ≤ 2 * m j
  rpos : ∀ i j, 0 < r i j
  hyperbolic : ∀ j, 2 ^ 53 < m j →
    (∀ i, 2 ≤ r i j) ∧ (∑ i, 1 / (r i j : ℝ)) < 1
  start : ∀ i a, (X i a 0 : ℝ) = fixedCount (t i) a
  finish : ∀ i a, X i a d ≤ u
  fibres : ∀ i a (j : Fin d), ∃ k : Fin (X i a (j.val + 1)) → ℕ,
    X i a j.val = ∑ y, k y ∧
    ∀ y, FibreBound (m j) (k y) (¬ r i j ∣ a)

def weight (m : ℕ) : ℝ := max 0 (log m - 53 * log 2)

theorem weight_pos_iff {m : ℕ} (hm : 0 < m) : 0 < weight m ↔ 2 ^ 53 < m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.log_lt_log_iff (show (0 : ℝ) < 2 ^ 53 by positivity) hm'
  rw [Real.log_pow] at h
  norm_num at h
  rw [weight, lt_max_iff, lt_self_iff_false, false_or, sub_pos]
  exact h.trans (by norm_cast)

private theorem local_decay {m k : ℕ} (hm : 0 < m)
    (h : FibreBound m k True) : (k : ℝ) ≤ m * exp (-weight m / 5) := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero]; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hp := div_pos hk' hm'
  have hl := log_le_log (by positivity) (h.2 trivial (Nat.pos_of_ne_zero hk))
  rw [Real.log_mul hm'.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  rw [mul_comm, ← div_le_iff₀ hm', ← Real.log_le_iff_le_exp hp]
  have h0 := Real.log_nonpos hp.le ((div_le_one hm').mpr (by exact_mod_cast h.1))
  unfold weight
  rcases max_choice (0 : ℝ) (log m - 53 * log 2) with e | e <;> rw [e] <;> linarith

/-- Multiply successive conditional bounds, including the case of zero
    fixed fibres. -/
private theorem multiply_steps {d : ℕ} (X : ℕ → ℝ) (c : Fin d → ℝ)
    (hc : ∀ j, 0 ≤ c j) (h : ∀ j : Fin d, X j ≤ c j * X (j.val + 1)) :
    X 0 ≤ (∏ j, c j) * X d := by
  induction d generalizing X with
  | zero => simp
  | succ d ih =>
    have hi := ih (fun i => X (i + 1)) (fun j => c j.succ)
      (fun j => hc j.succ) (fun j => h j.succ)
    rw [Fin.prod_univ_succ, mul_assoc]
    exact (h 0).trans (mul_le_mul_of_nonneg_left hi (hc 0))

namespace Tower

variable (T : Tower)

def W : ℝ := ∑ j, weight (T.m j)

def loss (i : Fin 3) (a : ℕ) (j : Fin T.d) : ℝ :=
  if T.r i j ∣ a then 0 else weight (T.m j)

def missed (i : Fin 3) (a : ℕ) : ℝ := ∑ j, T.loss i a j

theorem fixed_decay (i : Fin 3) (a : ℕ) :
    fixedCount (T.t i) a ≤ (T.n : ℝ) * exp (-T.missed i a / 5) := by
  let c (j : Fin T.d) := (T.m j : ℝ) * exp (-T.loss i a j / 5)
  have hc : ∀ j, 0 ≤ c j := by intro j; unfold c; positivity
  have hstep : ∀ j : Fin T.d, (T.X i a j : ℝ) ≤ c j * T.X i a (j.val + 1) := by
    intro j
    obtain ⟨k, hk, h⟩ := T.fibres i a j
    rw [hk, Nat.cast_sum]
    calc
      _ ≤ ∑ _y : Fin (T.X i a (j.val + 1)), c j := by
        apply sum_le_sum
        intro y _
        unfold c loss
        split_ifs with hr
        · simpa using (show (k y : ℝ) ≤ T.m j by exact_mod_cast (h y).1)
        exact local_decay (T.mpos j) ⟨(h y).1, fun _ => (h y).2 hr⟩
      _ = _ := by simp [mul_comm]
  rw [← T.start]
  refine (multiply_steps (fun j => (T.X i a j : ℝ)) c hc hstep).trans ?_
  refine (mul_le_mul_of_nonneg_left (show (T.X i a T.d : ℝ) ≤ T.u by
      exact_mod_cast T.finish i a) (prod_nonneg fun j _ => hc j)).trans_eq ?_
  unfold c missed
  simp_rw [div_eq_mul_inv]
  rw [prod_mul_distrib, ← exp_sum, ← sum_mul, ← sum_neg_distrib, T.degree,
    Nat.cast_mul, Nat.cast_prod]
  ring

end Tower
end TriangularFiniteness

namespace TriangularFiniteness.Tower

variable (T : Tower)

def L : ℝ := 5 * log 168

private theorem Lpos : 0 < L :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

private theorem first_power (i : Fin 3) : ∃ b : ℕ, 0 < b ∧ T.missed i b < L ∧
    ∀ a : ℕ, 0 < a → a < b → L ≤ T.missed i a := by
  have hex : ∃ b : ℕ, 0 < b ∧ T.missed i b < L := by
    refine ⟨∏ j, T.r i j, prod_pos (fun j _ => T.rpos i j), ?_⟩
    have hz : T.missed i (∏ j, T.r i j) = 0 := by
      exact sum_eq_zero fun j hj => if_pos (dvd_prod_of_mem (T.r i) hj)
    rw [hz]
    exact Lpos
  classical
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ ha hab =>
    le_of_not_gt fun h => Nat.find_min hex hab ⟨ha, h⟩⟩

private theorem loss_nonneg (i : Fin 3) (a : ℕ) (j : Fin T.d) :
    0 ≤ T.loss i a j := by unfold loss; split <;> simp [weight]

/-- A common step survives all three exclusions. This is the only use of
    the factor 3 in the threshold on total weight. -/
theorem select_orders (hw : 3 * L < T.W) :
    ∃ b : Fin 3 → ℕ, (∀ i, 2 ≤ b i) ∧ (∑ i, 1 / (b i : ℝ)) < 1 ∧
      (∀ i, T.missed i (b i) < L) ∧
      (∀ i a, 0 < a → a < b i → L ≤ T.missed i a) := by
  choose b hb hmiss hmin using T.first_power
  have hsum : (∑ j, ∑ i, T.loss i (b i) j) < T.W := by
    rw [sum_comm]
    refine lt_trans ?_ hw
    change (∑ i, T.missed i (b i)) < _
    rw [Fin.sum_univ_three]
    linarith [hmiss 0, hmiss 1, hmiss 2]
  obtain ⟨j, _, hj⟩ := exists_lt_of_sum_lt hsum
  have hp := lt_of_le_of_lt (sum_nonneg fun i _ => T.loss_nonneg i (b i) j) hj
  obtain ⟨hr, hh⟩ := T.hyperbolic j ((weight_pos_iff (T.mpos j)).mp hp)
  have hle (i : Fin 3) : T.r i j ≤ b i := by
    apply Nat.le_of_dvd (hb i)
    by_contra hn
    have hi := single_le_sum (f := fun i => T.loss i (b i) j)
      (fun i _ => T.loss_nonneg i (b i) j) (mem_univ i)
    have this : T.loss i (b i) j < weight (T.m j) := hi.trans_lt hj
    rw [loss, if_neg hn] at this
    exact (lt_irrefl _ this)
  refine ⟨b, fun i => (hr i).trans (hle i), lt_of_le_of_lt ?_ hh, hmiss, hmin⟩
  apply sum_le_sum
  intro i _
  exact one_div_le_one_div_of_le (by exact_mod_cast T.rpos i j) (by exact_mod_cast hle i)

/-- For a prime window, no positive smaller exponent can vanish at
    any step of positive weight where that window vanishes. -/
theorem prime_loss {i : Fin 3} {a b : ℕ} (hp : b.Prime) (ha : 0 < a) (hab : a < b) :
    T.W ≤ T.missed i b + T.missed i a := by
  unfold W missed
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hw : 0 < weight (T.m j)
  · have hr := (T.hyperbolic j ((weight_pos_iff (T.mpos j)).mp hw)).1 i
    by_cases h : T.r i j ∣ b
    · have h' := (hp.eq_one_or_self_of_dvd _ h).resolve_left (by omega)
      have hd : ¬ T.r i j ∣ a := fun e => by have := Nat.le_of_dvd ha e; omega
      simp [loss, h, hd]
    rw [loss, if_neg h]
    exact le_add_of_nonneg_right (T.loss_nonneg _ _ _)
  exact (le_of_not_gt hw).trans (add_nonneg (T.loss_nonneg _ _ _) (T.loss_nonneg _ _ _))

private theorem genus_aux {b : Fin 3 → ℕ} (hb : ∀ i, 2 ≤ b i) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i a, 0 < a → a < b i → exp (-T.missed i a / 5) ≤ ε) :
    (T.n : ℝ) * (1 - (∑ i, 1 / (b i : ℝ)) - 3 * ε) ≤ 2 * (T.g : ℝ) - 2 := by
  have hh (i : Fin 3) : cycleCount (T.t i) ≤ (T.n : ℝ) * (1 / (b i : ℝ) + ε) :=
    cycle_upper (T.t i) (by have := hb i; omega) he fun a ha ha' =>
      (T.fixed_decay i a).trans
        (mul_le_mul_of_nonneg_left (h i a ha ha') (Nat.cast_nonneg _))
  rw [T.rh, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith [hh 0, hh 1, hh 2]

/-- The nonexceptional gap absorbs all the fixed-point losses. At (2,3,7)
    each loss is at most 168 times the exponential for the full weight. -/
theorem genus_weighted (hw : 3 * L < T.W) :
    (T.n : ℝ) / 42 - 504 * T.n * exp (-T.W / 5) ≤ 2 * (T.g : ℝ) - 2 := by
  obtain ⟨b, hb, hdef, hm, hmin⟩ := T.select_orders hw
  rcases defect_gap hb hdef with h | ⟨hs, hp⟩
  · have hh : ∀ i a, 0 < a → a < b i → exp (-T.missed i a / 5) ≤ 1 / 168 := by
      intro i a ha hab
      have hex : (1 / 168 : ℝ) = exp (-log 168) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 168), one_div]
      rw [hex, Real.exp_le_exp]
      have := hmin i a ha hab
      unfold L at this
      linarith
    refine le_trans ?_ (T.genus_aux hb (by norm_num) hh)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T.n),
      show (0 : ℝ) ≤ 504 * T.n * exp (-T.W / 5) by positivity]
  have hh : ∀ i a, 0 < a → a < b i →
      exp (-T.missed i a / 5) ≤ 168 * exp (-T.W / 5) := by
    intro i a ha hab
    have h := hm i
    unfold L at h
    calc
      _ ≤ exp (log 168 + -T.W / 5) := by
        rw [Real.exp_le_exp]
        linarith [T.prime_loss (i := i) (hp i) ha hab]
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 168)]
  refine le_trans ?_ (T.genus_aux hb (by positivity) hh)
  rw [hs]
  exact le_of_eq (by ring)

end TriangularFiniteness.Tower

namespace TriangularFiniteness.Tower

variable (T : Tower)

/-- Count small residue sizes directly, without sorting the steps. -/
theorem small_steps (Q : ℕ) : #{j | T.q j ≤ Q} ≤ Q ^ 4 := by
  let s : Finset (Fin T.d) := {j | T.q j ≤ Q}
  have hmap : ∀ j ∈ s, T.q j ∈ Icc 1 Q :=
    fun j hj => mem_Icc.mpr ⟨T.qpos j, (mem_filter.mp hj).2⟩
  calc
    _ = ∑ j ∈ s, (1 : ℕ) := by simp [s]
    _ = ∑ q ∈ Icc 1 Q, ∑ _j ∈ s with T.q _j = q, (1 : ℕ) :=
      (sum_fiberwise_of_maps_to hmap (fun _ => 1)).symm
    _ ≤ ∑ _q ∈ Icc 1 Q, Q ^ 3 := by
      apply sum_le_sum
      intro q hq
      simp only [sum_const, smul_eq_mul, mul_one]
      have h := card_le_card (filter_subset_filter (fun j => T.q j = q) (subset_univ s))
      exact h.trans ((T.multiplicity q).trans (Nat.pow_le_pow_left (mem_Icc.mp hq).2 3))
    _ = _ := by simp [Nat.card_Icc, pow_succ, mul_comm]

private theorem log_degree : log T.n = log T.u + ∑ j, log (T.m j) := by
  have hp (j) : (0 : ℝ) < T.m j := by exact_mod_cast T.mpos j
  rw [T.degree, Nat.cast_mul, Nat.cast_prod,
    Real.log_mul (by exact_mod_cast T.upos.ne') (prod_pos (fun j _ => hp j)).ne',
    Real.log_prod _ _ (fun j _ => (hp j).ne')]

/-- At small q, discard at most 53 log 2 per step. Above Q, charge this
    loss to δ log m using the lower bound on m. -/
theorem weight_lower {δ R : ℝ} {Q : ℕ} (hδ : 0 ≤ δ) (hle : δ ≤ 1) (hR : 0 < R)
    (hQ : 2 * R ≤ Q) (h : 53 * log 2 ≤ δ * log R) :
    (1 - δ) * log T.n ≤ T.W + (log 4 + ((1 - δ) * (53 * log 2)) * (Q : ℝ) ^ 4) := by
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hu : (1 - δ) * log T.u ≤ log 4 := by
    have hu' : (1 : ℝ) ≤ T.u := by exact_mod_cast T.upos
    have hu4 : (T.u : ℝ) ≤ 4 := by exact_mod_cast T.final_size
    linarith [log_le_log (by linarith : 0 < (T.u : ℝ)) hu4,
      mul_nonneg hδ (log_nonneg hu')]
  have hstep (j : Fin T.d) :
      (1 - δ) * log (T.m j) ≤ weight (T.m j) +
        (if T.q j ≤ Q then (1 : ℝ) else 0) * ((1 - δ) * (53 * log 2)) := by
    have hbase : log (T.m j) - 53 * log 2 ≤ weight (T.m j) := le_max_right _ _
    split_ifs with hq
    · have h0 : 0 ≤ weight (T.m j) := le_max_left _ _
      linarith [mul_nonneg hδ h0, mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hle)]
    have hR' : R ≤ T.m j := by
      have hh : Q < 2 * T.m j := by have := T.min_size j; omega
      have hh' : (Q : ℝ) < 2 * T.m j := by exact_mod_cast hh
      linarith
    linarith [mul_le_mul_of_nonneg_left (log_le_log hR hR') hδ]
  have hs := sum_le_sum (s := univ) (fun j _ => hstep j)
  rw [sum_add_distrib, ← sum_mul, sum_boole] at hs
  have hc : (#{j | T.q j ≤ Q} : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast T.small_steps Q
  rw [T.log_degree, mul_add, mul_sum]
  unfold W
  have h0 : 0 ≤ 1 - δ := sub_nonneg.mpr hle
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 - δ) * (53 * log 2))]

/-- Explicit numerical cutoff on the logarithmic scale. -/
theorem cutoff_log (h : T.W ≤ 3 * L) : log T.n ≤ (2 : ℝ) ^ 226 * log 2 := by
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h168 : log 168 ≤ 8 * log 2 := by
    have := Real.log_le_log (show (0 : ℝ) < 168 by norm_num)
      (show (168 : ℝ) ≤ 2 ^ 8 by norm_num)
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  have hl := T.weight_lower (δ := 53 / 54) (Q := 2 ^ 55) (R := 2 ^ 54)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by rw [Real.log_pow]; norm_num; linarith)
  unfold L at h
  norm_num at hl ⊢
  linarith

end TriangularFiniteness.Tower

namespace TriangularFiniteness.Tower

variable (T : Tower)

private theorem exp_threshold : exp (-(3 * L) / 5) = 1 / 168 ^ 3 := by
  rw [show -(3 * L) / 5 = -((3 : ℕ) * log 168) by unfold L; norm_num; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 168), one_div]

theorem degree_large_weight (hw : 3 * L < T.W) :
    (T.n : ℝ) ≤ 168 * ((T.g : ℝ) - 1) := by
  have he : exp (-T.W / 5) ≤ 1 / 168 ^ 3 := by
    rw [← exp_threshold, Real.exp_le_exp]; linarith
  have hn := Nat.cast_nonneg (α := ℝ) T.n
  linarith [T.genus_weighted hw, mul_le_mul_of_nonneg_left he hn]

private theorem degree_from_log {K : ℕ} (h : log T.n ≤ (K : ℝ) * log 2) :
    T.n ≤ 2 ^ K := by
  have hn : (0 : ℝ) < T.n := by exact_mod_cast T.npos
  have hr : (T.n : ℝ) ≤ 2 ^ K :=
    (Real.log_le_log_iff hn (by positivity)).mp (by rwa [Real.log_pow])
  exact_mod_cast hr

/-- Effective bound in Theorem B. The genus term is in ℝ to retain the
    negative sign of g−1 for a sphere. -/
theorem degree_bound :
    (T.n : ℝ) ≤ max ((2 : ℝ) ^ (2 ^ 226 : ℕ)) (168 * ((T.g : ℝ) - 1)) := by
  rcases le_or_gt T.W (3 * L) with hw | hw
  · apply le_max_of_le_left
    have hc : log T.n ≤ ((2 ^ 226 : ℕ) : ℝ) * log 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using T.cutoff_log hw
    exact_mod_cast T.degree_from_log hc
  exact le_max_of_le_right (T.degree_large_weight hw)

/-- Trade the smaller coefficient 504 for one valid also for W ≤ 3L. -/
theorem genus_all_weights :
    (T.n : ℝ) / 42 - (3 * 168 ^ 3) * T.n * exp (-T.W / 5) ≤ 2 * (T.g : ℝ) - 2 := by
  rcases le_or_gt T.W (3 * L) with hw | hw
  · have he : 1 / 168 ^ 3 ≤ exp (-T.W / 5) := by
      rw [← exp_threshold, Real.exp_le_exp]; linarith
    have hn : (1 : ℝ) ≤ T.n := by exact_mod_cast T.npos
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg T.n),
      Nat.cast_nonneg (α := ℝ) T.g]
  linarith [T.genus_weighted hw, show (0 : ℝ) ≤ T.n * exp (-T.W / 5) by positivity]

/-- Uniform in all the data of the tower, for every positive ε. -/
theorem genus_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Tower,
      (A.n : ℝ) / 42 - C * (A.n : ℝ) ^ ((4 : ℝ) / 5 + ε) ≤ 2 * (A.g : ℝ) - 2 := by
  let δ := min 1 (5 * ε)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hd5 : δ ≤ 5 * ε := min_le_right _ _
  let R := exp (53 * log 2 / δ)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 * R)
  let B := log 4 + ((1 - δ) * (53 * log 2)) * (Q : ℝ) ^ 4
  refine ⟨(3 * 168 ^ 3) * exp (B / 5), by positivity, ?_⟩
  intro A
  have hr : 53 * log 2 ≤ δ * log R := by
    unfold R
    rw [Real.log_exp, mul_div_cancel₀ _ hd.ne']
  have hl : (1 - δ) * log A.n ≤ A.W + B :=
    A.weight_lower hd.le hd1 (Real.exp_pos _) hQ.le hr
  have hn : (0 : ℝ) < A.n := by exact_mod_cast A.npos
  have hln : 0 ≤ log A.n := Real.log_nonneg (by exact_mod_cast A.npos)
  refine le_trans (sub_le_sub_left ?_ _) A.genus_all_weights
  rw [mul_assoc (3 * 168 ^ 3 : ℝ) (A.n : ℝ), mul_assoc (3 * 168 ^ 3 : ℝ) (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.rpow_def_of_pos hn, ← Real.exp_add, ← Real.log_le_iff_le_exp]
  · rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith [mul_le_mul_of_nonneg_right hd5 hln]
  positivity

end TriangularFiniteness.Tower

namespace TriangularFiniteness.Tower

abbrev Labelled := Σ n : ℕ, Fin 3 → Equiv.Perm (Fin n)

def marking (T : Tower) : Labelled := ⟨T.n, T.t⟩

/-- Count the marked permutation triples, so that presentations of a
    cover by arbitrarily many levels introduce no finiteness assumption. -/
theorem finite_markings (g : ℕ) :
    Set.Finite {p : Labelled | ∃ T : Tower, T.g ≤ g ∧ T.marking = p} := by
  have hd : ∃ d : ℕ, ∀ T : Tower, T.g ≤ g → T.n ≤ d := by
    refine ⟨max (2 ^ (2 ^ 226 : ℕ)) (168 * g), ?_⟩
    intro T hg
    rcases le_or_gt T.W (3 * L) with hw | hw
    · apply le_max_of_le_left
      apply degree_from_log
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using T.cutoff_log hw
    apply le_max_of_le_right
    have hg' : (T.g : ℝ) ≤ g := by exact_mod_cast hg
    have hb : (T.n : ℝ) ≤ 168 * g := by linarith [T.degree_large_weight hw]
    exact_mod_cast hb
  obtain ⟨d, bound⟩ := hd
  let A := Σ n : Fin (d + 1), Fin 3 → Equiv.Perm (Fin n.val)
  let forget : A → Labelled := fun p => ⟨p.1.val, p.2⟩
  apply (Set.finite_range forget).subset
  rintro _ ⟨T, hg, rfl⟩
  exact ⟨⟨⟨T.n, Nat.lt_succ_of_le (bound T hg)⟩, T.t⟩, rfl⟩

end TriangularFiniteness.Tower

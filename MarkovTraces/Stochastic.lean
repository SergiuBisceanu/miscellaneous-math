import MarkovTraces.Base

/-! Row sums and first-return equations. The series includes every possible
number of consecutive loops at the deleted state. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type} [Fintype ι] {d : Data ι} {M : Joint ι} {r s : ℝ}

def Normalized (d : Data ι) : Prop :=
  (∀ i, ∑ j, d.T i j = 1) ∧ (∑ j, d.u j) = 1 ∧ (∑ j, d.v j) = 1

def Joint.Stochastic (M : Joint ι) : Prop :=
  M.Nonneg ∧ (∀ i, (∑ j, M.D i j) + M.p i + M.q i = 1) ∧
  (∑ j, M.xO j) + M.xx + M.xy = 1 ∧ (∑ j, M.yO j) + M.yx + M.yy = 1

def Completes (d : Data ι) (M : Joint ι) : Prop := M.Stochastic ∧ Traces d M

theorem candidate_stochastic (hd : Normalized d) (hn : (candidate d r s).Nonneg) :
    (candidate d r s).Stochastic := by
  obtain ⟨ht, hu, hv⟩ := hd
  refine ⟨hn, fun i => ?_, ?_, ?_⟩
  · simp only [candidate, direct, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hu, hv]
    ring
  · simp only [candidate, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hv]
    ring
  · simp only [candidate, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hv]
    ring

private theorem departure_bound {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1 - p) :
    q / (1 - p) ≤ 1 := by
  rcases hp.eq_or_lt with h | h
  · simp [h]
  exact (div_le_one (by linarith : 0 < 1 - p)).2 hq

theorem completion_bounds (ha : d.a < 1) (hb : d.b < 1) (hm : Completes d M) :
    M.xx < 1 ∧ M.yy < 1 ∧ M.r ≤ 1 ∧ M.s ≤ 1 := by
  obtain ⟨⟨⟨_, _, _, hx, hy, _, hxy, hyx, _⟩, _, h1, h2⟩,
    _, _, _, h3, _, _, _, h4⟩ := hm
  have tx : 0 ≤ ∑ j, M.xO j := Finset.sum_nonneg fun j _ => hx j
  have ty : 0 ≤ ∑ j, M.yO j := Finset.sum_nonneg fun j _ => hy j
  have px : M.xx ≤ 1 := by linarith
  have py : M.yy ≤ 1 := by linarith
  have hr : 0 ≤ M.r := div_nonneg hxy (sub_nonneg.mpr px)
  have hs : 0 ≤ M.s := div_nonneg hyx (sub_nonneg.mpr py)
  exact ⟨by linarith [mul_nonneg hxy hs], by linarith [mul_nonneg hyx hr],
    departure_bound px (by linarith), departure_bound py (by linarith)⟩

omit [Fintype ι] in
theorem erased_state_series {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (inward outward : ℝ) :
    HasSum (fun n : ℕ => inward * (t ^ n * outward)) (inward * (outward / (1-t))) := by
  simpa only [div_eq_mul_inv, mul_comm (1 - t)⁻¹ outward] using
    (((hasSum_geometric_of_lt_one ht ht').mul_right outward).mul_left inward)

/-- Probability of the next visible step, summing over hidden loops. -/
def step (base inward loop outward : ℝ) : ℝ :=
  base + ∑' n : ℕ, inward * (loop ^ n * outward)

theorem step_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (b i o : ℝ) :
    step b i t o = b + i * (o / (1-t)) := by
  rw [step, (erased_state_series ht ht' i o).tsum_eq]

def Returns (d : Data ι) (M : Joint ι) : Prop :=
  (∀ i j, step (M.D i j) (M.q i) M.yy (M.yO j) = d.T i j - d.c i * d.u j) ∧
  (∀ i, step (M.p i) (M.q i) M.yy M.yx = d.c i) ∧
  (∀ j, step (M.xO j) M.xy M.yy (M.yO j) = (1 - d.a) * d.u j) ∧
  step M.xx M.xy M.yy M.yx = d.a ∧
  (∀ i j, step (M.D i j) (M.p i) M.xx (M.xO j) = d.T i j - d.f i * d.v j) ∧
  (∀ i, step (M.q i) (M.p i) M.xx M.xy = d.f i) ∧
  (∀ j, step (M.yO j) M.yx M.xx (M.xO j) = (1 - d.b) * d.v j) ∧
  step M.yy M.yx M.xx M.xy = d.b

private theorem step_at_one (b i o : ℝ) : step b i 1 o = b := by
  simp [step, tsum_const]

theorem returns_iff (hm : M.Stochastic) : Returns d M ↔ Traces d M := by
  have hn := hm.1
  obtain ⟨_, _, _, hx, hy, hxx, hxy, hyx, hyy⟩ := hn
  have eqStep (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (b i o : ℝ) :
      step b i t o = b + i * (o / (1-t)) := by
    rcases ht'.eq_or_lt with h | h
    · simp [h, step_at_one]
    exact step_eq ht h b i o
  have px : M.xx ≤ 1 := by
    linarith [hm.2.2.1, show 0 ≤ ∑ j, M.xO j from Finset.sum_nonneg fun j _ => hx j]
  have py : M.yy ≤ 1 := by
    linarith [hm.2.2.2, show 0 ≤ ∑ j, M.yO j from Finset.sum_nonneg fun j _ => hy j]
  simp only [Returns, Traces, Joint.r, Joint.s, eqStep _ hxx px, eqStep _ hyy py]

end MarkovTraces

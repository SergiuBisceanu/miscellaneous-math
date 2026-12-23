import MarkovTraces.Blocks

/-!
# A single common state

Start with the view that leaves the common state more often. Divert a
fraction of its returns through the other private set. This preserves the
first trace and realizes the second with the required entrance row.
-/

namespace MarkovTraces.Single

open MarkovTraces.Blocks
open scoped Matrix

noncomputable section

variable {X Y : Type*}

/-- Input hypotheses for one view on the singleton overlap. -/
structure Kernel [Fintype X] [DecidableEq X] (K : View Unit X) : Prop where
  normalized : K.Normalized
  regular : IsUnit (1 - K.A).det
  d : ∀ i j, 0 ≤ K.D i j
  c : ∀ i j, 0 ≤ K.C i j
  e : ∀ i j, 0 ≤ K.E i j
  a : ∀ i j, 0 ≤ K.A i j

/-- Probability of moving from the common state to the private set. -/
def mass [Fintype X] (K : View Unit X) : ℝ := ∑ i, K.C () i

private def ones (I : Type*) : Matrix I Unit ℝ := Matrix.of fun _ _ => 1

/-- The portion of an exit from the first private set diverted to each
state of the second. -/
def onward [Fintype X] (K : View Unit X) (L : View Unit Y) : Matrix Unit Y ℝ :=
  Matrix.of fun _ j => L.C () j / mass K

def cross [Fintype X] (K : View Unit X) (L : View Unit Y) : Matrix X Y ℝ :=
  ones X * onward K L

/-- Leave both private transition blocks unchanged and split the first
private set's exits into direct returns and detours. -/
def joint [Fintype X] [Fintype Y] (K : View Unit X) (L : View Unit Y) :
    Extension Unit X Y :=
  ⟨K.D, K.C, 0, K.E * (1 - onward K L * ones Y), K.A, K.E * onward K L,
    L.E, 0, L.A⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {K : View Unit X} {L : View Unit Y}

omit [Fintype Y] [DecidableEq Y] in
private lemma hit (hk : K.Normalized) : K.E = (1 - K.A) * ones X := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ones] using
    congrFun (eq_sub_iff_add_eq.mpr hk.2) i

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private lemma common (hk : K.Normalized) : (1 : Matrix Unit Unit ℝ) = K.D + K.C * ones X := by
  ext i j
  cases i
  cases j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, ones] using (congrFun hk.1 ()).symm

private lemma compatible (hk : Kernel K) (hl : Kernel L) :
    Compatible K L (ones X) (ones Y) 1 :=
  ⟨hk.regular, hl.regular, hit hk.normalized, hit hl.normalized,
    common hk.normalized, common hl.normalized⟩

omit [DecidableEq X] in
private lemma entrance (hl : Kernel L) (hle : mass L ≤ mass K) :
    L.C = K.C * cross K L := by
  rw [cross, ← Matrix.mul_assoc]
  ext i j
  cases i
  simp [Matrix.mul_apply, ones, onward]
  change L.C () j = mass K * (L.C () j / mass K)
  by_cases hp : mass K = 0
  · have hj : L.C () j ≤ mass L :=
      Finset.single_le_sum (fun i _ => hl.c () i) (Finset.mem_univ j)
    rw [hp, zero_mul]
    exact le_antisymm (hj.trans (hle.trans hp.le)) (hl.c () j)
  · rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hp]

private lemma reconstructs (hk : Kernel K) (hl : Kernel L) (hle : mass L ≤ mass K) :
    Reconstructs K L (ones X) (ones Y) 1 (joint K L) (cross K L) 0 := by
  have hc := compatible hk hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [joint]
  · simpa [joint] using (entrance hl hle)
  · simp [joint]
  · simp [joint]
  · simp only [joint, Matrix.zero_mul, sub_zero, hc.commonX, add_sub_cancel_right]
  · simp only [joint, cross, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← hc.hitX]
  · simp only [joint, Matrix.zero_mul, sub_zero, ← hc.hitY]
  · simp only [joint, cross, ← Matrix.mul_assoc, ← hc.hitX]
  · simp [joint]

private lemma nonneg (hk : Kernel K) (hl : Kernel L)
    (hle : mass L ≤ mass K) : (joint K L).Nonneg := by
  have hp : 0 ≤ mass K := Finset.sum_nonneg (fun i _ => hk.c () i)
  have ht : 0 ≤ 1 - mass L / mass K := by
    rcases hp.eq_or_lt with he | hp
    · simp [← he]
    · exact sub_nonneg.mpr ((div_le_one hp).mpr hle)
  refine ⟨hk.d, hk.c, fun _ _ => le_rfl, ?_, hk.a, ?_, hl.e, fun _ _ => le_rfl, hl.a⟩
  · intro i j
    cases j
    simpa [joint, Matrix.mul_apply, onward, ones, div_eq_mul_inv, ← Finset.sum_mul, mass] using
      mul_nonneg (hk.e i ()) ht
  · intro i j
    simpa [joint, Matrix.mul_apply, onward] using
      mul_nonneg (hk.e i ()) (div_nonneg (hl.c () j) hp)

/-- With the larger entrance mass first, this explicit common extension
is stochastic and has the prescribed traces. -/
theorem singleton_completion (hk : Kernel K) (hl : Kernel L)
    (hle : mass L ≤ mass K) :
    (joint K L).Nonneg ∧ (joint K L).Normalized ∧
      HasTraces K L (joint K L) (cross K L) 0 := by
  have hc := compatible hk hl
  have h := reconstructs hk hl hle
  exact ⟨nonneg hk hl hle, h.normalized hc hk.normalized hl.normalized, h.hasTraces hc⟩

/-- Every two stochastic views with one common state and regular private
blocks admit a stochastic common extension. Either cross block may vanish. -/
theorem exists_singleton_completion (hk : Kernel K) (hl : Kernel L) :
    ∃ (M : Extension Unit X Y) (R : Matrix X Y ℝ) (S : Matrix Y X ℝ),
      M.Nonneg ∧ M.Normalized ∧ HasTraces K L M R S ∧ (R = 0 ∨ S = 0) := by
  rcases le_total (mass L) (mass K) with hle | hle
  · obtain ⟨hn, hu, ht⟩ := singleton_completion hk hl hle
    exact ⟨_, _, _, hn, hu, ht, Or.inr rfl⟩
  · let N := joint L K
    let M : Extension Unit X Y := ⟨N.d, N.q, N.p, N.g, N.b, N.w, N.e, N.z, N.a⟩
    obtain ⟨hn, hu, ht⟩ := singleton_completion hl hk hle
    obtain ⟨hd, hp, hq, he, ha, hz, hg, hw, hb⟩ := hn
    refine ⟨M, 0, cross L K, ⟨hd, hq, hp, hg, hb, hw, he, hz, ha⟩, ?_, ?_, Or.inl rfl⟩
    · exact ⟨(add_right_comm _ _ _).trans hu.1, (add_right_comm _ _ _).trans hu.2.2,
        (add_right_comm _ _ _).trans hu.2.1⟩
    · exact ⟨ht.invY, ht.invX, ht.exitY, ht.exitX, ht.dy, ht.cy, ht.ey, ht.ay,
        ht.dx, ht.cx, ht.ex, ht.ax⟩

end
end MarkovTraces.Single

import FourteenCovers.ArithmeticMonodromy

/-! Conversion between the first coefficient basis and the six independent
translations on the sheets. Each marked vector acts by a shift of five,
with the opposite displacement at its other endpoint. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting FirstLayer MatrixLayer Congruence
noncomputable section

def coordinate (p : ℕ) (j : Axis) : Axis → ZMod p := fun i => if i = j then 5 else 0

def shift (p : ℕ) (i : Axis) := Voltage.translation (coordinate p i)

theorem shift_apply (p : ℕ) (i : Axis) (j : Voltage.Flag) (z : ZMod p) :
    shift p i (j,z) = (j,z+5*(Voltage.weight i j : ZMod p)) := by
  simp [shift,Voltage.translation,coordinate,ite_mul]

theorem pole (p : ℕ) : Voltage.T p^5 = shift p 0 := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  have he : Voltage.poleStep i = 5 * Voltage.weight 0 i := Voltage.pole_weights 0 i
  rw [Voltage.fifth_power,shift_apply,he,Int.cast_mul,Int.cast_ofNat]

def moved (g : Voltage.Step) (i j : Axis) : Prop :=
  ∀ k, Voltage.weight j (g.go k) = Voltage.weight i k

private instance (g : Voltage.Step) (i j : Axis) : Decidable (moved g i j) := by
  unfold moved
  infer_instance

private theorem flip_step : moved Voltage.r 0 1 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem turn_steps :
    moved Voltage.t 1 2 ∧ moved Voltage.t 2 3 ∧ moved Voltage.t 3 4 ∧
    moved Voltage.t 4 5 ∧ moved Voltage.t 5 1 := by decide +kernel

theorem shift_conj (p : ℕ) (g : Voltage.Step) (n : ℕ)
    (period : ∀ i, (g.trace (n+1) i).1 = i) {i j : Axis} (h : moved g i j) :
    g.lift p n period * shift p i * (g.lift p n period)⁻¹ = shift p j := by
  apply mul_right_cancel (b := g.lift p n period)
  rw [inv_mul_cancel_right]
  apply Equiv.ext
  rintro ⟨k,z⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_apply, Voltage.Step.lift_apply,
    Voltage.Step.lift_apply, shift_apply, h k, add_right_comm]

section Identification
variable {A B L G : Type*} [CommRing A] [CommRing B] [Group L] [Group G]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] {D : RingData A B} {S : Realization L G A}
  (T : Generators D S p) (hs : S.q (T.r^2) = 1) (ρ : G →* Equiv.Perm (Voltage.Sheet p))

def paired (i : Axis) : Prop :=
  ∃ g ∈ level D S 1, coeff D S 1 g = (T.lift hs).data.frame.axis i ∧ ρ g = shift p i


theorem paired_zero (ht : ρ (S.q T.t) = Voltage.T p) : paired T hs ρ 0 := by
  let d := T.lift hs
  refine ⟨S.q T.t ^ 5, d.fifth.1, ?_, by rw [map_pow,ht,pole]⟩
  rw [Frame.axis, MatrixLayer.Data.chart]
  simpa [vectors,build] using d.fifth.2

theorem paired_one (hr : ρ (S.q T.r) = Voltage.R p)
    (h : paired T hs ρ 0) : paired T hs ρ 1 := by
  obtain ⟨g,hg,hc,he⟩ := h
  let d := (T.lift hs).data
  refine ⟨_,(normal D S 1).conj_mem g hg (S.q T.r),?_,?_⟩
  · rw [coeff_conj D S le_rfl D.length _ hg,hc,Frame.axis,Frame.axis,
      MatrixLayer.Data.chart,MatrixLayer.Data.chart,
      recover _ (build_trace d.pair d.unit _)]
    exact congrArg entries (MatrixLayer.flip d.pair d.unit)
  · rw [map_mul,map_mul,map_inv,he,hr]
    exact shift_conj p _ _ _ flip_step

theorem paired_next (ht : ρ (S.q T.t) = Voltage.T p) {i j : Axis}
    (m : moved Voltage.t i j)
    (v : turn (T.lift hs).data.x (T.lift hs).data.half (vectors (T.lift hs).data.x i) =
      vectors (T.lift hs).data.x j)
    (h : paired T hs ρ i) : paired T hs ρ j := by
  obtain ⟨g,hg,hc,he⟩ := h
  let d := (T.lift hs).data
  refine ⟨_,(normal D S 1).conj_mem g hg (S.q T.t),?_,?_⟩
  · rw [coeff_conj D S le_rfl D.length _ hg,hc,Frame.axis,Frame.axis,
      MatrixLayer.Data.chart,MatrixLayer.Data.chart,
      recover _ (build_trace d.pair d.unit _)]
    have e := MatrixLayer.rotate d.pair d.two_half d.unit (vectors d.x i)
    change turn d.x d.half (vectors d.x i) = vectors d.x j at v
    rw [v] at e
    exact congrArg entries e
  · rw [map_mul,map_mul,map_inv,he,ht]
    exact shift_conj p _ _ _ m

theorem paired_axes (hr : ρ (S.q T.r) = Voltage.R p) (ht : ρ (S.q T.t) = Voltage.T p)
    (i : Axis) : paired T hs ρ i := by
  let d := (T.lift hs).data
  obtain ⟨v₂,v₃,v₄,v₅,_⟩ := pentagon d.pair.root d.two_half
  obtain ⟨m₂,m₃,m₄,m₅,_⟩ := turn_steps
  have h₀ := paired_zero T hs ρ ht
  have h₁ := paired_one T hs ρ hr h₀
  have h₂ := paired_next T hs ρ ht m₂ v₂ h₁
  have h₃ := paired_next T hs ρ ht m₃ v₃ h₂
  have h₄ := paired_next T hs ρ ht m₄ v₄ h₃
  have h₅ := paired_next T hs ρ ht m₅ v₅ h₄
  fin_cases i <;> assumption


variable [FiniteDimensional (ZMod p) B]

def displacements : V B →ₗ[ZMod p] Axis → ZMod p :=
  (5 : ZMod p) • (T.lift hs).data.frame.basis.equivFun.toLinearMap

theorem displacements_axis (i : Axis) :
    displacements T hs ((T.lift hs).data.frame.basis i) = coordinate p i := by
  ext j
  change 5 * ((T.lift hs).data.frame.basis.equivFun ((T.lift hs).data.frame.basis i) j) = _
  rw [Module.Basis.equivFun_self, coordinate]
  by_cases h : i = j <;> simp [h,eq_comm]

def realizes (v : V B) : Prop :=
  ∃ g ∈ level D S 1, coeff D S 1 g = v ∧
    ρ g = Voltage.translation (displacements T hs v)

theorem realizes_zero : realizes T hs ρ 0 := by
  refine ⟨1,(level D S 1).one_mem,?_,?_⟩
  · exact (coeff_ker D S le_rfl D.length (level D S 1).one_mem).mpr (level D S 2).one_mem
  · rw [map_one,map_zero]
    apply Equiv.ext
    rintro ⟨i,z⟩
    simp [Voltage.translation]

theorem realizes_add (u v : V B) (hu : realizes T hs ρ u) (hv : realizes T hs ρ v) :
    realizes T hs ρ (u+v) := by
  obtain ⟨g,hg,hc,he⟩ := hu
  obtain ⟨g',hg',hc',he'⟩ := hv
  refine ⟨g*g', (level D S 1).mul_mem hg hg', ?_, ?_⟩
  · rw [coeff_mul D S le_rfl D.length hg hg',hc,hc']
  · rw [map_mul,he,he',map_add,Voltage.translation_add]

theorem realizes_smul (v : V B) (hv : realizes T hs ρ v) (a : ZMod p) :
    realizes T hs ρ (a • v) := by
  have h (n : ℕ) : realizes T hs ρ (n • v) := by
    induction n with
    | zero => rw [zero_smul]; exact realizes_zero T hs ρ
    | succ n ih => rw [succ_nsmul]; exact realizes_add T hs ρ _ _ ih hv
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using h a.val

theorem realizes_all (hr : ρ (S.q T.r) = Voltage.R p) (ht : ρ (S.q T.t) = Voltage.T p)
    (v : V B) : realizes T hs ρ v := by
  rw [← (T.lift hs).data.frame.basis.sum_repr v]
  refine Finset.sum_induction _ _ (realizes_add T hs ρ) (realizes_zero T hs ρ) ?_
  intro i _
  apply realizes_smul
  unfold realizes
  rw [displacements_axis,Frame.basis_axis]
  exact paired_axes T hs ρ hr ht i

theorem translation_formula (hr : ρ (S.q T.r) = Voltage.R p) (ht : ρ (S.q T.t) = Voltage.T p)
    (hk : ρ.ker = level D S 2) {g : G} (hg : g ∈ level D S 1) :
    ρ g = Voltage.translation (displacements T hs (coeff D S 1 g)) := by
  obtain ⟨x,hx,hc,he⟩ := realizes_all T hs ρ hr ht (coeff D S 1 g)
  rw [← he, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk]
  have hi := (level D S 1).inv_mem hg
  rw [← coeff_ker D S le_rfl D.length ((level D S 1).mul_mem hi hx),
    coeff_mul D S le_rfl D.length hi hx, hc, ← coeff_mul D S le_rfl D.length hi hg,
    inv_mul_cancel]
  exact (coeff_ker D S le_rfl D.length (level D S 1).one_mem).mpr (level D S 2).one_mem

end Identification


variable {p n : ℕ} [Fact p.Prime]

def sheets (hp : 5 < p) (hn : 2 ≤ n) : GroupAt hp hn →* Equiv.Perm (Voltage.Sheet p) :=
  (Voltage.monodromy p).subtype.comp (squareMap hp hn)

theorem sheets_r (hp : 5 < p) (hn : 2 ≤ n) :
    sheets hp hn (marked hp hn r) = Voltage.R p := by
  change (action p r).val = _
  rw [action,r,FreeGroup.lift_apply_of]
  simp [FlagTable.perm]

theorem sheets_t (hp : 5 < p) (hn : 2 ≤ n) :
    sheets hp hn (marked hp hn t) = Voltage.T p := by
  change (action p t).val = _
  rw [action,t,FreeGroup.lift_apply_of]
  simp [FlagTable.perm]

theorem sheets_ker (hp : 5 < p) (hn : 2 ≤ n) :
    (sheets hp hn).ker = (F hp hn).P 2 := by
  rw [← squareMap_ker hp hn]
  ext g
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

abbrev axes (hp : 5 < p) (hn : 2 ≤ n) :=
  ((generators hp hn).lift (pair hp hn).sign).data.frame.axes

theorem sheets_axis (hp : 5 < p) (hn : 2 ≤ n) (i : Axis) :
    ∃ g ∈ (F hp hn).P 1, (F hp hn).coeff 1 g = (axes hp hn).v i ∧
      sheets hp hn g = shift p i := by
  simp only [axes,Frame.axes,Frame.basis_axis]
  exact paired_axes (generators hp hn) (pair hp hn).sign (sheets hp hn)
    (sheets_r hp hn) (sheets_t hp hn) i

theorem sheets_translation (hp : 5 < p) (hn : 2 ≤ n) {g : GroupAt hp hn}
    (hg : g ∈ (F hp hn).P 1) :
    sheets hp hn g = Voltage.translation
      ((5 : ZMod p) • (axes hp hn).v.equivFun ((F hp hn).coeff 1 g)) :=
  translation_formula (generators hp hn) (pair hp hn).sign (sheets hp hn)
    (sheets_r hp hn) (sheets_t hp hn) (sheets_ker hp hn) hg

end
end FourteenCovers.CyclotomicSquare.Arithmetic

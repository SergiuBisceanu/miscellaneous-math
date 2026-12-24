import Puthoff.Compare
import Puthoff.Sweep
import Puthoff.Hinge

/-! Convex order and the exact fourth moment for a nested Kepler mixture. -/
open MeasureTheory Set Real
noncomputable section
namespace Puthoff.Compare

def observation (s d : ℝ) :=
  ∫ x in Ioi (0 : ℝ), x * exp (-x) * Hinge.radical (s-d) (s+d) x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b : Ω → ℝ} {ν : Measure ℝ} {m u k W : ℝ → ℝ}

/-- The mixing probability is measured in eccentric anomaly.
The radial data are its first moment and the signed radical tests. -/
structure Mixture (μ : Measure Ω) (a b : Ω → ℝ) : Prop where
  centers : Centers μ a
  ellipse : ∀ᵐ ω ∂μ, 0 ≤ b ω ∧ b ω < a ω
  mean : ∫ ω, a ω ∂μ = 2
  finite : ∀ s d, 0 ≤ d → Integrable (fun ω => Hinge.orbit (a ω) (b ω) s d) μ
  radial : ∀ s d, 0 ≤ d →
    (∫ ω, Hinge.orbit (a ω) (b ω) s d ∂μ) = observation s d

theorem contact (D : Sweep.Data m u k W) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Hinge.orbit (m x) x (m y) y = max (m x - m y) 0 := by
  rcases le_total x y with h|h
  · have hl : m y - y ≤ m x - x := D.left.antitoneOn hx hy h
    have hr : m x + x ≤ m y + y := D.right.monotoneOn hx hy h
    rw [Hinge.inner hx hl hr, max_eq_right (sub_nonpos.mpr (D.centers.monotoneOn hx hy h))]
  · have hl : m x - x ≤ m y - y := D.left.antitoneOn hy hx h
    have hr : m y + y ≤ m x + x := D.right.monotoneOn hy hx h
    rw [Hinge.outer hy hl hr, max_eq_left (sub_nonneg.mpr (D.centers.monotoneOn hy hx h))]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem mean_test (M : Mixture μ a b) {s d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun ω => Hinge.orbit (a ω) (b ω) s d - a ω + s) μ ∧
    (∫ ω, Hinge.orbit (a ω) (b ω) s d - a ω + s ∂μ) = observation s d - 2 + s := by
  have i := M.finite s d hd
  have j := M.centers.first
  refine ⟨(i.sub j).add (integrable_const s), ?_⟩
  rw [integral_add (show Integrable (fun ω => Hinge.orbit (a ω) (b ω) s d - a ω) μ from i.sub j) (integrable_const s), integral_sub i j, M.mean,
    M.radial s d hd, integral_const]
  simp

private theorem parity (s y : ℝ) : max (y-s) 0 - y + s = put y s := by
  unfold put
  rcases le_total y s with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem Mixture.test (M : Mixture μ a b) {s d : ℝ} (hd : 0 ≤ d) :
    observation s d - 2 + s ≤ premium μ a s := by
  rw [← (mean_test M hd).2, premium]
  apply integral_mono_ae (mean_test M hd).1 (M.centers.put_int s)
  filter_upwards [M.ellipse] with ω ho
  rw [← parity]
  linarith only [Hinge.bound (a := a ω) (s := s) ho.1 hd]

theorem Mixture.tight (D : Sweep.Data m u k W) (N : Mixture ν m id)
    {d : ℝ} (hd : 0 ≤ d) :
    premium ν m (m d) = observation (m d) d - 2 + m d := by
  rw [← (mean_test N hd).2, premium]
  apply integral_congr_ae
  filter_upwards [N.ellipse] with x hx
  rw [id_eq, contact D (show 0 ≤ x from hx.1) hd, parity]

theorem dominates (D : Sweep.Data m u k W) (N : Mixture ν m id)
    (M : Mixture μ a b) {s : ℝ} (hs : 0 < s) : premium ν m s ≤ premium μ a s := by
  by_cases h : s ≤ m 0
  · have hz : premium ν m s = 0 := by
      unfold premium
      apply integral_eq_zero_of_ae
      filter_upwards [N.ellipse] with x hx
      have hx' : 0 ≤ x := hx.1
      exact max_eq_right (sub_nonpos.mpr (h.trans (D.centers.monotoneOn (left_mem_Ici) hx' hx')))
    rw [hz, premium]
    exact integral_nonneg fun _ => le_max_right _ _
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hs.le (D.center.mono Icc_subset_Ici_self)
    (show s ∈ Icc (m 0) (m s) from ⟨(not_le.mp h).le, (D.regular s hs).le⟩)
  rw [← he, Mixture.tight D N hd.1]
  exact M.test hd.1

theorem optimal (D : Sweep.Data m u k W) (N : Mixture ν m id)
    (M : Mixture μ a b) : cost ν m ≤ cost μ a ∧ moment μ a ≤ moment ν m :=
  compare N.centers M.centers (fun _ hs => dominates D N M hs)

def attainable : Set ℝ :=
  {z | ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ) (A B : ℝ → ℝ),
    Mixture ρ A B ∧ z = moment ρ A}

theorem maximum (D : Sweep.Data m u k W) (N : Mixture ν m id) :
    IsGreatest attainable (moment ν m) := by
  refine ⟨⟨ν, inferInstance, m, id, N, rfl⟩, ?_⟩
  rintro z ⟨ρ,i,A,B,M,rfl⟩
  letI := i
  exact (optimal D N M).2
end Puthoff.Compare

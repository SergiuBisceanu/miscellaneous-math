import TriangularFiniteness.RetainedDVR

/-! A coordinate of the simultaneous determinant-one image. Different
    coordinates may lie in one block and even have different fields.
    The sole comparison with the block is equality of projective kernels. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Local ProductAction ProductAction.DVR TestImage

variable {G J ι : Type} [Group G] {Q : ι → Type} [∀ i, Group (Q i)]
variable {B : Residues G Q}

def Klein (B : Residues G Q) (i : ι) : Prop :=
  ∃ s ∈ B.S i, ∃ t ∈ B.S i, s ≠ 1 ∧ s^2 = 1 ∧ t ≠ 1 ∧ t^2 = 1 ∧ s ≠ t ∧ s*t = t*s

def ordinary {G : Type} [Group G] (L : Level) (raw : G →* SL L.ringAt) :
    G →* SL (Parameter.Residue L.R) :=
  (reduceSL (Parameter.reduction L.positive)).comp raw

def residueClass {G : Type} [Group G] (L : Level) (raw : G →* SL L.ringAt) :
    G →* Projective (Parameter.Residue L.R) :=
  (rep _).comp (ordinary L raw)

structure Place (B : Residues G Q) where
  level : Level
  raw : G →* SL level.ringAt
  block : ι
  kernel : (residueClass level raw).ker = (B.ρ block).ker

namespace Place
variable (P : Place B)

abbrev K := Parameter.Residue P.level.R
instance : Field P.K := Ideal.Quotient.field _

abbrev ring := P.level.ringAt

def parameter : Parameter P.ring P.K := Parameter.ofDVR P.level.positive

def modπ := ordinary P.level P.raw

def proj : G →* Projective P.K := residueClass P.level P.raw

theorem eq_one (g : G) : P.proj g = 1 ↔ B.ρ P.block g = 1 := by
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker]
  exact Iff.of_eq (congrArg (fun N : Subgroup G => g ∈ N) P.kernel)

theorem eq (g h : G) : P.proj g = P.proj h ↔ B.ρ P.block g = B.ρ P.block h := by
  simpa only [map_mul,map_inv,mul_inv_eq_one] using P.eq_one (g*h⁻¹)

theorem order (g : G) : orderOf (P.proj g) = orderOf (B.ρ P.block g) :=
  orderOf_eq_orderOf_iff.mpr (fun n => by simpa only [map_pow] using P.eq_one (g^n))

theorem square (g : G) (hn : B.ρ P.block g ≠ 1) (hs : B.ρ P.block g ^ 2 = 1) :
    P.modπ g ^ 2 = Adjoint.negId P.K := by
  apply Adjoint.square_neg
  apply Adjoint.trace_zero
  · exact (P.eq_one g).not.mpr hn
  change P.proj g ^ 2 = 1
  rw [← map_pow,P.eq_one,map_pow,hs]

def subgroup (n : ℕ) := (P.parameter.principal n).comap P.raw

instance subgroup_normal (n : ℕ) : (P.subgroup n).Normal := by
  unfold subgroup
  infer_instance

theorem first (g : G) : g ∈ P.subgroup 1 ↔ P.modπ g = 1 := P.parameter.residue _

theorem last (g : G) (h : g ∈ P.subgroup P.level.e) : P.raw g = 1 :=
  P.parameter.last _ h

theorem exponent_two (g : G) (h : (2 : P.K) = 0)
    {s : ℕ} (hs : 2 ≤ s) (ho : orderOf (B.ρ P.block g) = s) (even : Even s) :
    s = 2 := Adjoint.dyadic_order h (P.modπ g) hs ((P.order g).trans ho) even

theorem no_involution (h : (2 : P.K) ≠ 0) (g : G)
    (hg : g ∈ P.subgroup 1) (h₂ : g^2 = 1) : P.raw g = 1 :=
  P.parameter.square_one h hg (by rw [← map_pow,h₂,map_one])

theorem deeper (k : ℕ) (hk : 0 < k) (hle : k < P.level.e) (N H : Subgroup G)
    (hn : N.Normal) (hi : N ≤ P.subgroup k)
    (advance : ∀ x ∈ N, x ∈ P.subgroup (k+1) → x ∈ H)
    (four : (2 : P.K) ≠ 0 → Klein B P.block) : Step B N H := by
  by_cases two : (2 : P.K) = 0
  · apply Step.two
    intro x hx
    apply advance _ (N.pow_mem hx _)
    change P.raw (x^2) ∈ P.parameter.principal (k+1)
    rw [map_pow]
    exact P.parameter.square_deeper two hk hle (hi hx)
  obtain ⟨s,hs,t,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ := four two
  obtain ⟨u,rfl⟩ := B.onto P.block s
  obtain ⟨v,rfl⟩ := B.onto P.block t
  have ha : P.proj u ^ 2 = 1 := by rw [← map_pow,P.eq_one,map_pow,h₂]
  have hb : P.proj v ^ 2 = 1 := by rw [← map_pow,P.eq_one,map_pow,h₄]
  have hc : P.proj u * P.proj v = P.proj v * P.proj u := by
    rw [← map_mul,← map_mul,P.eq,map_mul,map_mul,h₆]
  let V := Adjoint.turns two (P.modπ u) (P.modπ v) ((P.eq_one u).not.mpr h₁) ha
    ((P.eq_one v).not.mpr h₃) hb ((P.eq u v).not.mpr h₅) hc
  let f := fun x => P.parameter.coeff k (P.raw x)
  refine Step.odd P.block _ _ hs ht f V hn ?_ ?_ ?_ ?_
  · intro x hx y hy
    unfold f
    rw [map_mul]
    exact P.parameter.coeff_mul hk hle (hi hx) (hi hy)
  · intro x hx he
    exact advance x hx (P.parameter.deeper hk hle (hi hx) he)
  · intro g hg x hx
    unfold f
    rw [map_mul,map_mul,map_inv,P.parameter.coeff_conj hk hle _ (hi hx)]
    exact Adjoint.compatible (P.modπ g) (P.modπ u) ((P.eq _ _).mpr hg) _
  · intro g hg x hx
    unfold f
    rw [map_mul,map_mul,map_inv,P.parameter.coeff_conj hk hle _ (hi hx)]
    exact Adjoint.compatible (P.modπ g) (P.modπ v) ((P.eq _ _).mpr hg) _

end Place
end
end TriangularFiniteness.Reduction

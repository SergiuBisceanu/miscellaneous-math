import FourteenCovers.AxisMatrices
import FourteenCovers.FirstLayer

/-! From two residue matrices and a single fifth power to the full first
layer, the signed basis and the all-level classification. -/
namespace FourteenCovers.MatrixLayer
open AxisMatrices Lifting FirstLayer Module AllLevels
noncomputable section

variable {B : Type*} [CommRing B] {x δ : B} {R T : Mat B}

def entries : Mat B →ₗ[B] V B where
  toFun M := (M 0 0, M 0 1, M 1 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover (M : Mat B) (h : M.trace = 0) : matrix (entries M) = M := by
  simp [Matrix.trace, Fin.sum_univ_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (neg_eq_of_add_eq_zero_right h)

theorem entries_matrix (v : V B) : entries (matrix v) = v := rfl

def build (x : B) (R T : Mat B) (u : Bˣ) : V B →ₗ[B] Mat B where
  toFun v := (u : B) • (v.1 • R + v.2.1 • H x T + v.2.2 • J x R T)
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; module
  map_smul' a v := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; module

variable (P : Pair x R T) (hδ : 2*δ = 1) (u : Bˣ)
include P

theorem build_trace (v : V B) : (build x R T u v).trace = 0 := by
  simp [build,Matrix.trace_smul,P.trace_H,P.trace_J,P.trace_R]

include hδ in
theorem bijective : Function.Bijective (entries.comp (build x R T u)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have e := recover _ (build_trace P u v)
    rw [LinearMap.comp_apply] at hv
    rw [hv,show matrix (0 : V B) = 0 by ext i j; fin_cases i <;> fin_cases j <;> simp [matrix]] at e
    have eq := congrArg (fun M => (↑u⁻¹ : B) • M) e.symm
    simp only [build,LinearMap.coe_mk,AddHom.coe_mk,smul_smul,Units.inv_mul,one_smul,smul_zero] at eq
    obtain ⟨a,b,c⟩ := P.independent hδ _ _ _ eq
    exact Prod.ext a (Prod.ext b c)
  · intro v
    have z : (matrix v).trace = 0 := by simp [Matrix.trace,Fin.sum_univ_two,matrix]
    obtain ⟨a,b,c,e⟩ := P.spans hδ ((↑u⁻¹ : B) • matrix v)
      (by rw [Matrix.trace_smul,z,smul_zero])
    refine ⟨(a,b,c),?_⟩
    change entries ((u : B) • (a • R + b • H x T + c • J x R T)) = v
    rw [e,smul_smul,Units.mul_inv,one_smul,entries_matrix]

theorem flip : ad R (build x R T u (vectors x 0)) = build x R T u (vectors x 1) := by
  simp [vectors,build,P.ad_R_H,sub_eq_add_neg]

include hδ in
theorem rotate (v : V B) :
    ad T (build x R T u v) = build x R T u (turn x δ v) := by
  simp only [build,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_add,
    P.ad_T_R hδ,P.ad_T_H,P.ad_T_J hδ,turn]
  match_scalars <;> first | ring1 | linear_combination -(u : B) * v.2.1 * hδ

omit P
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] {G : Type*} [Group G]

/-- Local arithmetic input. The first coefficient is known at one
element only. Conjugation of attainable coefficients is required for
the two named matrices, without any generation hypothesis. -/
structure Data (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (F : Filtration G B) where
  x : B
  R : Mat B
  T : Mat B
  pair : Pair x R T
  unit : Bˣ
  two : (2 : ZMod p) ≠ 0
  expand : ∀ y : B, ∃ a b : ZMod p, y = algebraMap (ZMod p) B a + x * algebraMap (ZMod p) B b
  rank : finrank (ZMod p) B = 2
  fifth : F.Hit ⊤ 1 (entries ((unit : B) • H x T))
  conj : ∀ M, M = R ∨ M = T → ∀ v, F.Hit ⊤ 1 v → F.Hit ⊤ 1 (entries (ad M (matrix v)))

namespace Data
variable {F : Filtration G B} (d : Data p F)

def half (_d : Data p F) : B := algebraMap (ZMod p) B (2 : ZMod p)⁻¹

theorem two_half : 2 * d.half = 1 := by
  simpa [half,map_ofNat] using congrArg (algebraMap (ZMod p) B) (mul_inv_cancel₀ d.two)

def frame : Frame (ZMod p) B where
  x := d.x
  golden := d.pair.root
  two := d.two
  expand := d.expand
  rank := d.rank
  chart := LinearEquiv.ofBijective _ (bijective d.pair d.two_half d.unit)

theorem chart (v : V B) :
    d.frame.chart v = entries (build d.x d.R d.T d.unit v) := rfl

def seed : Seed F d.frame where
  δ := d.half
  half := d.two_half
  pole := by
    rw [Frame.axis,d.chart]
    simpa [vectors,build] using d.fifth
  flip := by
    unfold Frame.axis
    rw [d.chart,d.chart]
    intro h
    have e := d.conj _ (.inl rfl) _ h
    rw [show d.frame.x = d.x from rfl, recover _ (build_trace d.pair _ _), MatrixLayer.flip d.pair] at e
    exact e
  rotate := by
    intro v
    rw [d.chart,d.chart]
    intro h
    have e := d.conj _ (.inr rfl) _ h
    rw [recover _ (build_trace d.pair _ _), MatrixLayer.rotate d.pair d.two_half] at e
    exact e

include d in
theorem full (e₂ : 2 ≤ F.e) (v : V B) : F.Hit ⊤ 1 v :=
  d.seed.full e₂ v

variable {L Q E I U : Type*} [Group L] [Group Q] [Group E] [Fintype I]
  {M : I → Type*} [∀ i, Group (M i)] {D : I → Subgroup L} {π : L →* E}
  {ψ : ∀ i, L →* M i} {H₀ : Subgroup L} [AddCommGroup U]
  [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] [FiniteDimensional (ZMod p) B]
  {u₀ : V B →ₗ[ZMod p] U} {b m : ℕ}

/-- The square test with axes constructed from R,T. No full-layer,
centralizer, rotation or signed-matrix hypothesis remains. -/
theorem sphere_iff (genus : Subgroup L → ℕ) (tower : Tower genus)
    (a : Sheets H₀ (genus H₀)) (blocks : Blocks D π ψ)
    (bounds : ∀ i, (∃ h ∈ D i, ∃ y, a.action h y ≠ y) → Estimates a)
    (ρ : L →* G) (Z : Subgroup L) (hz : Z ≤ H₀)
    (sign : ∀ y ∈ ρ.ker, ∃ z ∈ Z, π z = π y)
    (red : G →* Q) (ker : red.ker = F.P 2)
    (e₂ : 2 ≤ F.e) (down : F.P 2 ≤ F.P 1)
    (hp : 5 < p) (klein : genus ((F.P 1).comap ρ) = 0)
    (square : let S := ((H₀.map ρ).map red).comap red
              SquareData F S d.frame.axes u₀ p b m (genus (S.comap ρ))) :
    genus H₀ = 0 ↔ (∀ i, D i ≤ a.action.ker) ∧ F.P 2 ≤ H₀.map ρ ∧
      (F.P 1 ≤ H₀.map ρ ∨ (finrank (ZMod p) U = 1 ∧ b = 2)) :=
  AllLevels.sphere_iff genus tower a blocks bounds ρ Z hz sign red ker e₂ down
    (d.full e₂) hp klein square

end Data
end
end FourteenCovers.MatrixLayer

namespace FourteenCovers.MatrixLayer
open AxisMatrices Lifting FirstLayer Module AllLevels
noncomputable section

/-- At the original level use the lift M, its trace and the rules for
leading coefficients. The hypothesis on the fifth power specifies the
coefficient convention at −I. It supplies neither an expansion of M^5
nor its value in the first layer. -/
structure Lift (A B G : Type*) [CommRing A] [CommRing B] [Group G]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (F : Filtration G B) where
  q : A →+* B
  X : A
  t : A
  M : Mat A
  g : G
  R : Mat B
  det : M.det = 1
  trace : M.trace = X
  relation : X^2 = 2 + t
  complement : IsUnit (X^2 + X - 1)
  pair : Pair (q X) R (q.mapMatrix M)
  two : (2 : ZMod p) ≠ 0
  expand : ∀ y : B, ∃ a b : ZMod p, y = algebraMap (ZMod p) B a + q X * algebraMap (ZMod p) B b
  rank : finrank (ZMod p) B = 2
  coeff : ∀ Y : Mat A, M^5 = -1 + (t^2+t-1) • Y →
    g^5 ∈ F.P 1 ∧ F.coeff 1 (g^5) = entries (-(q.mapMatrix Y))
  conj : ∀ N, N = R ∨ N = q.mapMatrix M → ∀ v, F.Hit ⊤ 1 v →
    F.Hit ⊤ 1 (entries (ad N (matrix v)))

namespace Lift

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] {F : Filtration G B} (d : Lift A B G p F)

def half (_d : Lift A B G p F) := algebraMap (ZMod p) B (2 : ZMod p)⁻¹

theorem two_half : 2*d.half = 1 := by
  simpa [half,map_ofNat] using congrArg (algebraMap (ZMod p) B) (mul_inv_cancel₀ d.two)

def scale : Bˣ := ⟨-d.half,-2,by rw [neg_mul_neg,mul_comm,d.two_half],
  by rw [neg_mul_neg,d.two_half]⟩

theorem fifth :
    d.g^5 ∈ F.P 1 ∧ F.coeff 1 (d.g^5) =
      entries ((d.scale : B) • H (d.q d.X) (d.q.mapMatrix d.M)) := by
  obtain ⟨u,hu⟩ := d.complement.exists_left_inv
  obtain ⟨Y,hY,hy⟩ := fifth_expansion d.q d.X d.t u d.M d.det d.trace d.relation hu
    d.pair.root rfl d.two_half
  obtain ⟨h,e⟩ := d.coeff Y hY
  rw [hy,← neg_smul] at e
  exact ⟨h,e⟩

def data : Data p F where
  x := d.q d.X
  R := d.R
  T := d.q.mapMatrix d.M
  pair := d.pair
  unit := d.scale
  two := d.two
  expand := d.expand
  rank := d.rank
  fifth := ⟨d.g^5, Subgroup.mem_top _, d.fifth⟩
  conj := d.conj

variable {L Q E I U : Type*} [Group L] [Group Q] [Group E] [Fintype I]
  {M : I → Type*} [∀ i, Group (M i)] {D : I → Subgroup L} {π : L →* E}
  {ψ : ∀ i, L →* M i} {H₀ : Subgroup L} [AddCommGroup U]
  [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] [FiniteDimensional (ZMod p) B]
  {u₀ : V B →ₗ[ZMod p] U} {b m : ℕ}

/-- Square rigidity and classification from the unexpanded determinant-one lift. -/
theorem sphere_iff (genus : Subgroup L → ℕ) (tower : Tower genus)
    (a : Sheets H₀ (genus H₀)) (blocks : Blocks D π ψ)
    (bounds : ∀ i, (∃ h ∈ D i, ∃ y, a.action h y ≠ y) → Estimates a)
    (ρ : L →* G) (Z : Subgroup L) (hz : Z ≤ H₀)
    (sign : ∀ y ∈ ρ.ker, ∃ z ∈ Z, π z = π y)
    (red : G →* Q) (ker : red.ker = F.P 2)
    (e₂ : 2 ≤ F.e) (down : F.P 2 ≤ F.P 1)
    (hp : 5 < p) (klein : genus ((F.P 1).comap ρ) = 0)
    (square : let S := ((H₀.map ρ).map red).comap red
              SquareData F S d.data.frame.axes u₀ p b m (genus (S.comap ρ))) :
    genus H₀ = 0 ↔ (∀ i, D i ≤ a.action.ker) ∧ F.P 2 ≤ H₀.map ρ ∧
      (F.P 1 ≤ H₀.map ρ ∨ (finrank (ZMod p) U = 1 ∧ b = 2)) :=
  Data.sphere_iff d.data genus tower a blocks bounds ρ Z hz sign red ker e₂ down
    hp klein square


end Lift
end
end FourteenCovers.MatrixLayer

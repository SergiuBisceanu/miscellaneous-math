import FourteenCovers.CosetVertices

/-!
## Translation stabilizers of branch cycles

Suppose x is a translation and xw belongs to the subgroup N. Conjugation
by N is trivial on the translation quotient. Taking an m-th power, once
w^m is a translation, therefore gives m times the label of x plus the
label of w^m equal to zero. At the first two fibres this forces x to
vanish. At the last fibre it gives precisely the line of the vertex.
-/

namespace FourteenCovers.Coset.Layer
open Square
noncomputable section

variable {G : Type} [Group G] {A D K U : Type*} [Group A] [Group D] [Field K]
  [AddCommGroup U] [Module K U] {q : RotationImage A D} {ρ : D →* Module.End K U}
  {H S : Subgroup G} (M : Layer q ρ H S)

theorem power (x w : G) (hx : x ∈ M.α.ker) (hw : x*w ∈ M.N) (m : ℕ) :
    (x*w)^m * (w^m)⁻¹ ∈ M.α.ker ∧ M.μ ((x*w)^m * (w^m)⁻¹) = m • M.μ x := by
  induction m with
  | zero => simp [M.zero]
  | succ m ih =>
    have e : (x*w)^(m+1)*(w^(m+1))⁻¹ =
        ((x*w)^m * x * ((x*w)^m)⁻¹) * ((x*w)^m * (w^m)⁻¹) := by
      rw [pow_succ,pow_succ]
      group
    rw [e]
    have hc := M.conj_mem hx ((x*w)^m)
    refine ⟨M.α.ker.mul_mem hc ih.1,?_⟩
    rw [M.add _ hc _ ih.1,M.fixed _ (M.N.pow_mem hw m) _ hx,ih.2,succ_nsmul,add_comm]

theorem relation {x w : G} (hx : x ∈ M.α.ker) (hw : x*w ∈ M.N)
    {m : ℕ} (hm : w^m ∈ M.α.ker) : m • M.μ x + M.μ (w^m) = 0 := by
  obtain ⟨hk,e⟩ := M.power x w hx hw m
  rw [← e, ← M.add _ hk _ hm]
  apply (M.ker _ (M.α.ker.mul_mem hk hm)).mp
  rw [inv_mul_cancel_right]
  exact (M.N.pow_mem hw m).1

theorem zpow {x : G} (hx : x ∈ M.α.ker) (k : ℤ) :
    M.μ (x^k) = k • M.μ x := by
  have he := map_zpow M.μHom (⟨x,hx⟩ : M.α.ker) k
  exact congrArg Multiplicative.toAdd he

private theorem powers (a g : G) (k : ℤ) (m : ℕ) :
    (g⁻¹ * a^k * g)^m = (g⁻¹ * a^m * g)^k := by
  have he (z : G) (n : ℤ) : (g⁻¹*z*g)^n = g⁻¹*z^n*g := by
    simpa using (conj_zpow (i := n) (a := g⁻¹) (b := z))
  rw [← zpow_natCast,he,he,← zpow_natCast a,← zpow_mul,← zpow_mul,mul_comm k]

theorem unramified {x a : G} (hx : x ∈ M.α.ker) {m : ℕ} (ha : a^m = 1)
    (hm : (m : K) ≠ 0) {g : G} {k : ℤ} (h : x*(g⁻¹*a^k*g) ∈ M.N) : M.μ x = 0 := by
  have e : (g⁻¹*a^k*g)^m = 1 := by rw [powers,ha]; simp
  have he := M.relation hx h (e.symm ▸ M.α.ker.one_mem : (g⁻¹*a^k*g)^m ∈ M.α.ker)
  rw [e,M.zero,add_zero,← Nat.cast_smul_eq_nsmul K,smul_eq_zero] at he
  exact he.resolve_left hm

theorem ramified {x a : G} (hx : x ∈ M.α.ker) {g : G} {m : ℕ}
    (ha : g⁻¹*a^m*g ∈ M.α.ker) (hm : (m : K) ≠ 0) {k : ℤ}
    (h : x*(g⁻¹*a^k*g) ∈ M.N) : ∃ c : K, c • M.μ (g⁻¹*a^m*g) = M.μ x := by
  have hk : (g⁻¹*a^k*g)^m ∈ M.α.ker := by
    rw [powers]
    exact M.α.ker.zpow_mem ha k
  have he := M.relation hx h hk
  rw [powers,M.zpow ha,← Nat.cast_smul_eq_nsmul K,← Int.cast_smul_eq_zsmul K] at he
  refine ⟨(m : K)⁻¹ * -(k : K),?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ hm]

variable [Finite G] {B : Type*} [CommRing B] [Algebra K B]
  {ax : AllLevels.Axes K B} {π : Lifting.V B →ₗ[K] U}
  {M} {s : SignedAction q ρ ax π} {t : Fin 3 → G} {v : EndPoint}

namespace Pole
variable (Z : M.Pole s t v)
include Z

theorem label {g : G} {b : s.Orbits} (h : M.bpoint t g = Z.mark b) :
    signedValue ax π (M.vertex s v g) = s.branches.label b := by
  obtain ⟨y,hy⟩ := M.represents s v b
  rw [Z.marked hy,Z.orbit_eq] at h
  obtain ⟨j,hj,e⟩ := h
  obtain ⟨w,hw,rfl⟩ := hy
  rw [← e,s.action,hj,map_one,Module.End.one_apply,hw]
  rfl

theorem branch {g : G} {u : U} (nz : u ≠ 0)
    (hu : ∃ c : K, c • signedValue ax π (M.vertex s v g) = u) :
    ∃ b, M.bpoint t g = Z.mark b ∧ ∃ c : K, c • s.branches.label b = u := by
  obtain ⟨c,hc⟩ := hu
  have hn : signedValue ax π (M.vertex s v g) ≠ 0 := by
    intro e
    rw [e,smul_zero] at hc
    exact nz hc.symm
  let w : Surviving ax π := ⟨_,hn⟩
  exact ⟨s.orbit w, (Z.marked ⟨w,rfl,rfl⟩).symm,c,hc⟩

end Pole

variable (M) (t : Fin 3 → G)

theorem fix_iff (i : Fin 3) (g : G) (x : M.α.ker) :
    letI := additivePoints (M.translation.onPoints t)
    M.μ x.val +ᵥ point (action M.N) t i (coset M.N g) =
      point (action M.N) t i (coset M.N g) ↔
      ∃ k : ℤ, x.val * (g⁻¹*(t i)^k*g) ∈ M.N := by
  change point (action M.N) t i (M.translation.move (M.μHom x) (coset M.N g)) = _ ↔ _
  rw [M.translation.move_coset,point_eq]
  apply exists_congr
  intro k
  change perm M.N _ (coset M.N g) = _ ↔ _
  rw [perm_coset,eq_comm,coset_eq,mul_inv_rev,inv_inv,mul_assoc,mul_assoc g⁻¹]

variable {M t} {p : ℕ} [CharP K p]

structure Periods (M : Layer q ρ H S) (s : SignedAction q ρ ax π) (t : Fin 3 → G)
    (v : EndPoint) : Prop extends M.Pole s t v where
  two : (t 0)^2 = 1
  three : (t 1)^3 = 1
  five : (t 2)^5 ∈ M.α.ker
  value : ∀ g, M.μ (g⁻¹*(t 2)^5*g) = signedValue ax π (M.vertex s v g)

namespace Periods
variable (P : M.Periods s t v)
include P

omit [Finite G] in
theorem member (g : G) : g⁻¹*(t 2)^5*g ∈ M.α.ker := by
  simpa using M.conj_mem P.five g⁻¹

theorem inertia (hp : 5 < p) (lift : ∀ c : K, ∃ k : ℤ, (k : K) = c)
    (y : Points (action M.N) t) (u : U) :
    letI := additivePoints (M.translation.onPoints t)
    u +ᵥ y = y ↔ u = 0 ∨ ∃ b,
      (projection (show M.N ≤ M.V from inf_le_right)).onPoints t y = P.toPole.mark b ∧
        ∃ c : K, c • s.branches.label b = u := by
  letI := additivePoints (M.translation.onPoints t)
  by_cases hu : u = 0
  · rw [hu,zero_vadd]
    exact iff_of_true rfl (.inl rfl)
  rw [or_iff_right hu]
  obtain ⟨i,a,rfl⟩ := point_surj y
  obtain ⟨g,rfl⟩ := Coset.onto M.N a
  obtain ⟨x,hx,rfl⟩ := M.full u
  have sm (n : ℕ) (h : 0 < n) (hn : n ≤ 5) : (n : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun d => (Nat.le_of_dvd h d).not_gt (by omega)
  rw [M.fix_iff t i g ⟨x,hx⟩,Projection.on_point,project_coset]
  constructor
  · rintro ⟨k,hk⟩
    fin_cases i
    · exact (hu (M.unramified hx P.two (sm 2 (by decide) (by decide)) hk)).elim
    · exact (hu (M.unramified hx P.three (sm 3 (by decide) (by decide)) hk)).elim
    · apply P.toPole.branch (g := g) hu
      rw [← P.value]
      exact M.ramified hx (P.member g) (sm 5 (by decide) (by decide)) hk
  · rintro ⟨b,hb,c,hc⟩
    have hi : i = 2 := by
      obtain ⟨a,ha⟩ := M.represents s v b
      rw [P.toPole.marked ha] at hb
      exact congrArg Sigma.fst hb
    subst i
    rw [← P.toPole.label (g := g) hb, ← P.value] at hc
    obtain ⟨k,hk⟩ := lift (-c)
    refine ⟨5*k,?_⟩
    change x * (g⁻¹ * (t 2) ^ (5*k) * g) ∈ M.N
    have e : g⁻¹ * (t 2) ^ (5*k) * g = (g⁻¹ * (t 2)^5 * g)^k := by
      rw [zpow_mul,show (t 2)^(5:ℤ) = (t 2)^5 from zpow_natCast _ 5]
      simpa using (conj_zpow (i := k) (a := g⁻¹) (b := (t 2)^5)).symm
    rw [e]
    have hm := M.α.ker.zpow_mem (P.member g) k
    have h := M.α.ker.mul_mem hx hm
    refine ⟨(M.ker _ h).mpr ?_,M.below h⟩
    rw [M.add _ hx _ hm, M.zpow (P.member g),← Int.cast_smul_eq_zsmul K,
      hk, neg_smul,hc,add_neg_cancel]


/-- Both regular projections, the symmetries and their branch data
are constructed from a subgroup and its layer representation. -/
def diagram (hp : 5 < p) (lift : ∀ c : K, ∃ k : ℤ, (k : K) = c) :
    Diagram s t (action M.α.ker) (action S) where
  Y := action M.N
  R := action M.V
  translation := additivePoints (M.translation.onPoints t)
  rotation := M.rotation.onPoints t
  baseRotation := M.base.onPoints t
  base := projection M.below
  T := M.translation.deck t inf_le_right M.below M.translation_split
  P := M.rotation.deck t inf_le_left M.hs M.rotation_split
  S := M.base.symmetry t
  compatible := M.compatible
  normal := M.normal
  mark := P.toPole.mark
  action := P.toPole.action
  inertia := P.inertia hp lift

end Periods
end
end FourteenCovers.Coset.Layer

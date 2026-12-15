import TriangularFiniteness.RetainedPlaces

/-! Raise one exponent at a time in the actual determinant-one image.
    Residues may be correlated. The filtration is never assumed to
    surject onto the full congruence layers. -/
namespace TriangularFiniteness.Reduction
noncomputable section
open scoped Classical
open Finset ProductAction Retained

variable {G J ι : Type} [Group G] {Q : ι → Type} [∀ i, Group (Q i)]
variable {B : Residues G Q}

private def prepend (N : Subgroup G) (L : Layers B) (h : Step B N (L.N 0)) : Layers B where
  N := fun i => Nat.casesOn i N L.N
  length := L.length + 1
  last := L.last
  step := by
    intro i hi
    cases i with
    | zero => exact h
    | succ k => exact L.step k (by omega)

/-- A finite collection of representations together with the common sign. -/
structure Joint (B : Residues G Q) (J : Type) where
  P : J → Place B
  faithful : ∀ g, (∀ j, (P j).raw g = 1) → g = 1
  z : G
  minus : ∀ j, (P j).raw z = Adjoint.negId _

namespace Joint
variable (D : Joint B J)

theorem sign : D.z ^ 2 = 1 := by
  apply D.faithful
  intro j
  rw [map_pow,D.minus,Adjoint.neg_sq]

def atDepth (d : J → ℕ) : Subgroup G := ⨅ j, (D.P j).subgroup (d j)

theorem mem (d : J → ℕ) (g : G) : g ∈ D.atDepth d ↔ ∀ j, g ∈ (D.P j).subgroup (d j) :=
  Subgroup.mem_iInf

instance normal (d : J → ℕ) : (D.atDepth d).Normal := by
  constructor
  intro g hg x
  apply (D.mem _ _).mpr
  intro j
  exact ((D.P j).subgroup_normal _).conj_mem _ ((D.mem _ _).mp hg j) _

def ordinaryKernel := D.atDepth (fun _ => 1)

theorem square (g : G) (h : ∀ i, B.ρ i g ≠ 1 ∧ B.ρ i g ^ 2 = 1) :
    g^2 * D.z⁻¹ ∈ D.ordinaryKernel := by
  apply (D.mem _ _).mpr
  intro j
  have hz : (D.P j).modπ D.z = Adjoint.negId _ := by
    change reduceSL _ ((D.P j).raw D.z) = _
    rw [D.minus,reduceSL_neg]
  rw [Place.first,map_mul,map_pow,map_inv,hz,(D.P j).square g (h _).1 (h _).2,mul_inv_cancel]

def Four : Prop := ∀ j, (2 : (D.P j).K) ≠ 0 → Klein B (D.P j).block

variable [Fintype J]

/-- At each step select one unsaturated coordinate. The remaining
    sum of lengths decreases strictly. -/
theorem filtration (four : D.Four) :
    ∃ L : Layers B, L.N 0 = D.ordinaryKernel := by
  let bound (d : J → ℕ) := ∑ j, ((D.P j).level.e - d j)
  have aux (n : ℕ) (d : J → ℕ) (hd : ∀ j, 1 ≤ d j ∧ d j ≤ (D.P j).level.e)
      (hb : bound d = n) : ∃ L : Layers B, L.N 0 = D.atDepth d := by
    induction n using Nat.strong_induction_on generalizing d with
    | h n ih =>
      by_cases he : ∀ j, d j = (D.P j).level.e
      · have ht : D.atDepth d = ⊥ := by
          apply bot_unique
          intro g hg
          apply Subgroup.mem_bot.mpr
          apply D.faithful
          intro j
          have hg' := (D.mem _ _).mp hg j
          rw [he] at hg'
          exact (D.P j).last g hg'
        exact ⟨⟨fun _ => ⊥,0,rfl,by simp⟩,ht.symm⟩
      push Not at he
      obtain ⟨j,hj⟩ := he
      have hl := lt_of_le_of_ne (hd j).2 hj
      let d' := Function.update d j (d j+1)
      have hd' (k : J) : 1 ≤ d' k ∧ d' k ≤ (D.P k).level.e := by
        by_cases h : k = j
        · subst k
          rw [show d' j = _ from Function.update_self j (d j+1) d]
          exact ⟨by omega,hl⟩
        rw [show d' k = _ from Function.update_of_ne h (d j+1) d]
        exact hd k
      have hlt : bound d' < n := by
        rw [← hb]
        apply sum_lt_sum
        · intro i _
          by_cases h : i = j
          · subst i
            simp only [d',Function.update_self]
            omega
          simp [d',h]
        exact ⟨j,mem_univ _,by simp only [d',Function.update_self]; omega⟩
      obtain ⟨L,hL⟩ := ih (bound d') hlt d' hd' rfl
      suffices h : Step B (D.atDepth d) (L.N 0) from ⟨prepend _ L h,rfl⟩
      rw [hL]
      apply (D.P j).deeper (d j) (hd j).1 hl _ _ (D.normal d)
        (fun g hg => (D.mem _ _).mp hg j) _ (four j)
      intro g hg hx
      apply (D.mem _ _).mpr
      intro i
      by_cases h : i = j
      · subst i; simpa [d'] using hx
      simpa [d',h] using (D.mem _ _).mp hg i
  exact aux _ (fun _ => 1) (fun j => ⟨le_rfl,(D.P j).level.positive⟩) rfl

include D in
theorem finite : Finite G := by
  letI (j : J) : Finite (D.P j).ring := DVR.finite_at _
  letI (j : J) : Fintype (D.P j).ring := Fintype.ofFinite _
  let f (g : G) (j : J) := (D.P j).raw g
  apply Finite.of_injective f
  intro x y he
  apply mul_inv_eq_one.mp
  apply D.faithful
  intro j
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact congrFun he j

theorem odd (h : ∀ j, (2 : (D.P j).K) ≠ 0) (x : G) (hx : x ∈ D.ordinaryKernel) :
    Odd (orderOf x) := by
  letI := D.finite
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k,hk⟩
  have hn := orderOf_pos x
  have ho : x^k = 1 := by
    apply D.faithful
    intro j
    apply (D.P j).no_involution (h j) _
      (((D.P j).subgroup 1).pow_mem ((D.mem _ _).mp hx j) _)
    rw [sq,← pow_add,← hk,pow_orderOf_eq_one]
  have := Nat.le_of_dvd (by omega : 0 < k) (orderOf_dvd_iff_pow_eq_one.mpr ho)
  omega

variable {C : Cover} (gen : Fin 3 → G)
  (ret : ∀ j i, orderOf (B.ρ j (gen i)) = C.s i)

include gen ret in
theorem parity : (∀ x ∈ D.ordinaryKernel, Odd (orderOf x)) ∨
    (Odd (C.s 0) ∧ Odd (C.s 1)) ∨ (Odd (C.s 0) ∧ Odd (C.s 2)) ∨
    (Odd (C.s 1) ∧ Odd (C.s 2)) := by
  by_cases ho : ∀ j, (2 : (D.P j).K) ≠ 0
  · exact .inl (D.odd ho)
  push Not at ho
  obtain ⟨j,hj⟩ := ho
  have h (i : Fin 3) : Odd (C.s i) ∨ C.s i = 2 := by
    rw [← Nat.not_even_iff_odd]
    exact or_iff_not_imp_left.mpr fun hn => (D.P j).exponent_two (gen i) hj
      (C.lower i) (ret _ _) (not_not.mp hn)
  have hh := C.hyp
  rw [Fin.sum_univ_three] at hh
  have nn (i : Fin 3) : 0 ≤ (C.s i : ℝ)⁻¹ := by positivity
  right
  rcases h 0 with h₀|h₀
  · rcases h 1 with h₁|h₁
    · exact .inl ⟨h₀,h₁⟩
    rcases h 2 with h₂|h₂
    · exact .inr (.inl ⟨h₀,h₂⟩)
    norm_num [h₁,h₂] at hh
    linarith [nn 0]
  rcases h 1 with h₁|h₁
  · rcases h 2 with h₂|h₂
    · exact .inr (.inr ⟨h₁,h₂⟩)
    norm_num [h₀,h₂] at hh
    linarith [nn 1]
  norm_num [h₀,h₁] at hh
  linarith [nn 2]

def lift (four : D.Four) (gen : Fin 3 → G)
    (ret : ∀ j i, orderOf (B.ρ j (gen i)) = C.s i) : Lift B C.s where
  layers := (D.filtration four).choose
  z := D.z
  sign := D.sign
  square g h := by rw [(D.filtration four).choose_spec]; exact D.square g h
  parity := by rw [(D.filtration four).choose_spec]; exact D.parity gen ret

end Joint
end
end TriangularFiniteness.Reduction

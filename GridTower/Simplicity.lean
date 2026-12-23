import GridTower.Primary
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Simplicity over the binary field

Starting from an element of a nontrivial normal subgroup, a commutator
fixes a coordinate vector. A further commutator confines all displacements
to that coordinate line. The final commutator is an elementary row addition.
Permuting the basis and Gaussian elimination finish the proof.
-/

namespace GridTower.Simplicity

noncomputable section

abbrev V (q : ℕ) := Fin q → ZMod 2
abbrev G (q : ℕ) := AddAut (V q)

variable {q : ℕ}

def basis (i : Fin q) : V q := Pi.single i 1

@[simp] theorem basis_self (i : Fin q) : basis i i = 1 := Pi.single_eq_same i _

theorem basis_other {i j : Fin q} (h : j ≠ i) : basis i j = 0 := Pi.single_eq_of_ne h _

theorem basis_ne (i : Fin q) : basis i ≠ 0 := by
  intro h
  have he := congrFun h i
  exact one_ne_zero ((basis_self i).symm.trans he)

private theorem bits : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

private def action (q : ℕ) : GL (Fin q) (ZMod 2) ≃* G q :=
  (Units.autEGL q).symm.trans (MulAutMultiplicative _)

private theorem action_apply (g : GL (Fin q) (ZMod 2)) (v : V q) :
    action q g v = g.val.mulVec v := rfl

private def elementary (i j : Fin q) (h : i ≠ j) : GL (Fin q) (ZMod 2) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j 1)
    (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

/-- Add coordinate j to coordinate i. -/
def shear (i j : Fin q) (h : i ≠ j) : G q := action q (elementary i j h)

theorem shear_apply (i j : Fin q) (h : i ≠ j) (v : V q) :
    shear i j h v = v + v j • basis i := by
  rw [shear, action_apply]
  change (Matrix.transvection i j (1 : ZMod 2)).mulVec v = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec,
    one_mul, basis, ← Pi.single_smul', smul_eq_mul, mul_one]
  rfl

theorem shear_ne (i j : Fin q) (h : i ≠ j) : shear i j h ≠ 1 := by
  intro he
  have ht := shear_apply i j h (basis j)
  rw [he, AddAut.one_apply, basis_self, one_smul] at ht
  exact basis_ne i (add_left_cancel (ht.symm.trans (add_zero _).symm))

/-- Gaussian elimination has no nonidentity diagonal factors over the binary field. -/
theorem generate (H : Subgroup (G q)) (hs : ∀ i j (h : i ≠ j), shear i j h ∈ H) : H = ⊤ := by
  apply H.eq_top_iff'.mpr
  intro x
  obtain ⟨g, rfl⟩ := (action q).surjective x
  let P (M : Matrix (Fin q) (Fin q) (ZMod 2)) :=
    ∃ a : GL (Fin q) (ZMod 2), a.val = M ∧ action q a ∈ H
  have hd (D : V q) (h : (Matrix.diagonal D).det ≠ 0) : P (Matrix.diagonal D) := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at h
    have hu : D = fun _ => 1 := funext fun i => (bits (D i)).resolve_left (h i (Finset.mem_univ _))
    rw [hu, Matrix.diagonal_one]
    exact ⟨1, rfl, by rw [map_one]; exact H.one_mem⟩
  have ht (t : Matrix.TransvectionStruct (Fin q) (ZMod 2)) : P t.toMatrix := by
    rcases t with ⟨i, j, h, c⟩
    rcases bits c with rfl | rfl
    · rw [Matrix.TransvectionStruct.toMatrix_mk, Matrix.transvection_zero]
      exact ⟨1, rfl, by rw [map_one]; exact H.one_mem⟩
    · exact ⟨elementary i j h, rfl, hs i j h⟩
  have hm : ∀ M N, Matrix.det M ≠ 0 → Matrix.det N ≠ 0 → P M → P N → P (M * N) := by
    rintro M N _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, rfl, by rw [map_mul]; exact H.mul_mem ha hb⟩
  obtain ⟨a, ha, hp⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero
    P g.val (Matrix.GeneralLinearGroup.det_ne_zero g) hd ht hm
  rwa [show g = a from _root_.Units.ext ha.symm]

private theorem moved (g : G q) (hg : g ≠ 1) : ∃ i, g (basis i) ≠ basis i := by
  by_contra! h
  apply hg
  apply AddEquiv.ext
  intro v
  have he (i : Fin q) : g (Pi.single i (v i)) = Pi.single i (v i) := by
    rcases bits (v i) with hi | hi
    · simp [hi]
    · rw [hi]; exact h i
  change g v = v
  calc
    _ = g (∑ i, Pi.single i (v i)) := congrArg g (Finset.univ_sum_single v).symm
    _ = _ := by rw [map_sum, Finset.sum_congr rfl (fun i _ => he i), Finset.univ_sum_single]

/-! ## Extracting a row addition from a nontrivial normal subgroup -/

/-- In dimension at least three, one of two coordinate functionals or their
sum vanishes on the specified vector. Choose both coordinates away from i. -/
private theorem perpendicular (hq : 3 ≤ q) (i : Fin q) (y : V q) :
    ∃ (t : G q) (f : V q → ZMod 2), f y = 0 ∧ f (basis i) = 0 ∧ (∃ v, f v = 1) ∧
      ∀ v, t v = v + f v • basis i := by
  obtain ⟨j, hj, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i hq
  obtain ⟨k, hk, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hq
  rcases bits (y j) with hy | hy
  · exact ⟨shear i j hj.symm, fun x => x j, hy, basis_other hj,
      ⟨basis j, basis_self _⟩, shear_apply _ _ _⟩
  rcases bits (y k) with hz | hz
  · exact ⟨shear i k hk.symm, fun x => x k, hz, basis_other hk,
      ⟨basis k, basis_self _⟩, shear_apply _ _ _⟩
  refine ⟨shear i j hj.symm * shear i k hk.symm, fun x => x k + x j, ?_, ?_, ?_, ?_⟩
  · change y k + y j = 0
    rw [hy, hz]
    decide
  · simp only [basis_other hk, basis_other hj, add_zero]
  · exact ⟨basis j, by simp only [basis_self, basis_other hkj, zero_add]⟩
  · intro v
    rw [AddAut.mul_apply, shear_apply, shear_apply, Pi.add_apply, Pi.smul_apply,
      basis_other hj, smul_zero, add_zero, add_assoc, add_smul]

variable {H : Subgroup (G q)}

private theorem comm_mem (hn : H.Normal) {g : G q} (hg : g ∈ H) (t : G q) :
    (g * t) * (t * g)⁻¹ ∈ H := by
  rw [mul_inv_rev, mul_assoc]
  exact H.mul_mem hg (by rw [← mul_assoc]; exact hn.conj_mem _ (H.inv_mem hg) t)

private theorem comm_apply (g t : G q) (v : V q) :
    ((g * t) * (t * g)⁻¹) (t (g v)) = g (t v) := by
  change ((g * t) * (t * g)⁻¹ * (t * g)) v = (g * t) v
  rw [inv_mul_cancel_right]

/-- If g moves a coordinate vector, a commutator with a shear along that
coordinate fixes the vector without becoming the identity. -/
private theorem fix_basis (hq : 3 ≤ q) (hn : H.Normal) (g : G q) (hg : g ∈ H)
    {i : Fin q} (hi : g (basis i) ≠ basis i) :
    ∃ x ∈ H, x ≠ 1 ∧ x (basis i) = basis i := by
  let y := g⁻¹ (basis i)
  have hy : g y = basis i := g.apply_symm_apply _
  obtain ⟨t, f, hz, hfi, ⟨v, hv⟩, ht⟩ := perpendicular hq i y
  have hty : t y = y := by rw [ht, hz, zero_smul, add_zero]
  have hti : t (basis i) = basis i := by rw [ht, hfi, zero_smul, add_zero]
  refine ⟨_, comm_mem hn hg t, ?_, ?_⟩
  · intro he
    have he' := DFunLike.congr_fun (mul_inv_eq_one.mp he) v
    change g (t v) = t (g v) at he'
    rw [ht, hv, one_smul, map_add, ht] at he'
    have ha := add_left_cancel he'
    rcases bits (f (g v)) with h | h
    · rw [h, zero_smul] at ha
      exact (map_ne_zero_iff g g.injective).mpr (basis_ne i) ha
    · rw [h, one_smul] at ha
      exact hi ha
  · have he := comm_apply g t y
    rwa [hy, hti, hty, hy] at he

private def Confined (i : Fin q) (g : G q) : Prop :=
  ∀ v j, j ≠ i → g v j = v j

/-- Once g fixes eᵢ, its commutator with a shear along eᵢ only changes
coordinate i. If g already has this property, keep it. -/
private theorem confine (hn : H.Normal) {g : G q} (hg : g ∈ H) (hne : g ≠ 1)
    {i : Fin q} (hi : g (basis i) = basis i) :
    ∃ x ∈ H, x ≠ 1 ∧ x (basis i) = basis i ∧ Confined i x := by
  by_cases hc : Confined i g
  · exact ⟨g, hg, hne, hi, hc⟩
  unfold Confined at hc
  push_neg at hc
  obtain ⟨v, j, hj, hv⟩ := hc
  let t := shear i j hj.symm
  let x := (g * t) * (t * g)⁻¹
  have ht (w : V q) : t w = w + w j • basis i := shear_apply _ _ _ _
  have he (w : V q) : x (t (g w)) = g w + w j • basis i := by
    change ((g * t) * (t * g)⁻¹) _ = _
    rw [comm_apply, ht, map_add, ZMod.map_smul, hi]
  refine ⟨x, comm_mem hn hg t, ?_, ?_, ?_⟩
  · intro h
    have hx := he v
    rw [h, AddAut.one_apply, ht] at hx
    have hcoord := congrFun (add_left_cancel hx) i
    exact hv (by simpa only [Pi.smul_apply, basis_self, smul_eq_mul, mul_one] using hcoord)
  · have h := he (basis i)
    simpa only [hi, ht, basis_other hj, zero_smul, add_zero] using h
  · intro w k hk
    obtain ⟨u, rfl⟩ := (t * g).surjective w
    change x (t (g u)) k = t (g u) k
    rw [he, ht]
    simp only [Pi.add_apply, Pi.smul_apply, basis_other hk, smul_zero, add_zero]

/-- A nontrivial confined map sends some eⱼ to eⱼ + eᵢ. -/
private theorem find_column {i : Fin q} {g : G q} (hne : g ≠ 1)
    (hi : g (basis i) = basis i) (hc : Confined i g) :
    ∃ j, j ≠ i ∧ g (basis j) = basis j + basis i := by
  obtain ⟨j, hj⟩ := moved g hne
  have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
  have he : g (basis j) i = 1 := by
    rcases bits (g (basis j) i) with h | h
    · apply False.elim
      apply hj
      funext a
      by_cases ha : a = i
      · rw [ha, h, basis_other hji.symm]
      · exact hc _ _ ha
    · exact h
  refine ⟨j, hji, ?_⟩
  funext a
  by_cases ha : a = i
  · rw [ha, he, Pi.add_apply, basis_self, basis_other hji.symm, zero_add]
  · rw [hc _ _ ha, Pi.add_apply, basis_other ha, add_zero]

private theorem extract (hq : 3 ≤ q) (hn : H.Normal) {g : G q} (hg : g ∈ H)
    (hne : g ≠ 1) {i : Fin q} (hi : g (basis i) = basis i) (hc : Confined i g) :
    ∃ (i j : Fin q) (h : i ≠ j), shear i j h ∈ H := by
  obtain ⟨j, hji, hj⟩ := find_column hne hi hc
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hq
  let t := shear j k hkj.symm
  have he : g * t = shear i k hki.symm * (t * g) := by
    apply AddEquiv.ext
    intro v
    have hv : t (g v) k = v k := by
      rw [show t = shear j k hkj.symm from rfl, shear_apply, Pi.add_apply, Pi.smul_apply,
        basis_other hkj, smul_zero, add_zero, hc v k hki]
    change g (t v) = shear i k hki.symm (t (g v))
    rw [shear_apply i k hki.symm (t (g v)), hv]
    change g (shear j k hkj.symm v) = shear j k hkj.symm (g v) + v k • basis i
    rw [shear_apply, shear_apply, map_add, ZMod.map_smul, hj, smul_add, hc v k hki, add_assoc]
  refine ⟨i, k, hki.symm, ?_⟩
  exact (mul_inv_eq_iff_eq_mul.mpr he) ▸ comm_mem hn hg t

/-- Coordinate permutations conjugate any elementary row addition to any other. -/
theorem conjugate_shear (i j : Fin q) (h : i ≠ j) (a b : Fin q) (hab : a ≠ b) :
    ∃ u : G q, u * shear i j h * u⁻¹ = shear a b hab := by
  let s := Equiv.swap i a
  let p := s.trans (Equiv.swap (s j) b)
  have hs : s i = a := Equiv.swap_apply_left _ _
  have ha : a ≠ s j := fun e => h (s.injective (hs.trans e))
  have hi : p i = a := by
    change Equiv.swap (s j) b (s i) = a
    rw [hs, Equiv.swap_apply_of_ne_of_ne ha hab]
  have hj : p j = b := Equiv.swap_apply_left _ _
  let u : G q := AddEquiv.arrowCongr p (AddEquiv.refl (ZMod 2))
  have hu (v : V q) (k : Fin q) : u v k = v (p.symm k) := rfl
  have hu' : u (basis i) = basis a := by
    funext k
    simp only [hu, basis, Pi.single_apply, p.symm_apply_eq, hi]
  refine ⟨u, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply AddEquiv.ext
  intro v
  rw [AddAut.mul_apply, AddAut.mul_apply, shear_apply, shear_apply, map_add,
    ZMod.map_smul, hu', hu v b, p.symm_apply_eq.mpr hj.symm]

theorem simpleAdd (q : ℕ) (hq : 3 ≤ q) : IsSimpleGroup (G q) := by
  refine (isSimpleGroup_iff _).mpr ⟨?_, ?_⟩
  · let i : Fin q := ⟨0, by omega⟩
    obtain ⟨j, hj, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i hq
    exact ⟨⟨_, _, shear_ne j i hj⟩⟩
  · intro N hn
    by_cases h : N = ⊥
    · exact .inl h
    right
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
    have hne : x.val ≠ 1 := fun e => hx (Subtype.ext e)
    obtain ⟨i, hi⟩ := moved x.val hne
    obtain ⟨g, hg, hg', hgi⟩ := fix_basis hq hn x.val x.property hi
    obtain ⟨r, hr, hr', hri, hc⟩ := confine hn hg hg' hgi
    obtain ⟨a, b, hab, hs⟩ := extract hq hn hr hr' hri hc
    apply generate
    intro j k hjk
    obtain ⟨u, hu⟩ := conjugate_shear a b hab j k hjk
    rw [← hu]
    exact hn.conj_mem _ hs u

theorem simple (q : ℕ) (hq : 3 ≤ q) : IsSimpleGroup (MulAut (Units.E q)) :=
  (MulAutMultiplicative (V q)).isSimpleGroup_congr.mpr (simpleAdd q hq)

end

end GridTower.Simplicity

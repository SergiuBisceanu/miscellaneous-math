import FourteenCovers.CyclotomicReduction

/-! The same element retains order 5p at the whole square and has
order five at each residue prime. Scalar means any scalar, with the
usual sign convention checked independently at the square. -/
namespace FourteenCovers.CyclotomicSquare.Lifts
open AxisMatrices FlagTable Voltage
open Polynomial (aeval cyclotomic)
noncomputable section

variable {p : ℕ} [Fact p.Prime] (L : Lifts p)

def scalarAt (I : Ideal (Ring p)) (M : Mat (Ring p)) : Prop :=
  ∃ k : Ring p, ∀ i j, (M-k • (1 : Mat (Ring p))) i j ∈ I

omit [Fact p.Prime] in
theorem scalarAt_iff (I : Ideal (Ring p)) (M : Mat (Ring p)) :
    scalarAt I M ↔ ∃ k : Ring p ⧸ I, (Ideal.Quotient.mk I).mapMatrix M = k • 1 := by
  let f := Ideal.Quotient.mk I
  have eq (k : Ring p) : (∀ i j, (M-k • (1 : Mat (Ring p))) i j ∈ I) ↔
      f.mapMatrix M = f k • 1 := by
    have h : f.mapMatrix (k • (1 : Mat (Ring p))) = f k • 1 := by
      ext i j
      by_cases e : i = j <;> simp [e]
    rw [← h, ← sub_eq_zero,← map_sub,← Matrix.ext_iff]
    exact forall_congr' fun i => forall_congr' fun j => Ideal.Quotient.eq_zero_iff_mem.symm
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(eq k).mp h⟩
  rintro ⟨u,h⟩
  obtain ⟨k,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨k,(eq k).mpr h⟩

theorem residue_pair (hp : 5 < p) (I : Ideal (Ring p)) (hi : (prime p).radical ≤ I) :
    let q := Ideal.Quotient.mk I
    AxisMatrices.Pair (q (z p + inverseRoot p)) (q.mapMatrix L.R) (q.mapMatrix L.T) := by
  intro q
  refine ⟨by rw [← RingHom.map_det,L.detR,map_one],by rw [← RingHom.map_det,L.detT,map_one],
    ?_,?_,?_,?_⟩
  · simpa [Matrix.trace_fin_two] using congrArg q L.trR
  · simpa [Matrix.trace_fin_two] using congrArg q L.trT
  · rw [← map_mul]
    simpa [Matrix.trace_fin_two] using congrArg q L.trRT
  · have h : q (aeval (z p) (cyclotomic 10 ℤ)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hi
      rw [radical hp]
      exact Ideal.subset_span (by simp)
    rw [tenth_eval _ _ (root_inverse p),map_mul,map_pow,map_sub,map_sub,map_pow,map_one] at h
    have hu := ((isUnit_of_mul_eq_one _ _ (root_inverse p)).map q).pow 2
    have hh := hu.mul_right_eq_zero.mp h
    linear_combination hh

variable {C : Type*} [CommRing C] [Nontrivial C] {u : C} {R T : Mat C}

theorem scalar_five (d : AxisMatrices.Pair u R T) (n : ℕ) :
    (∃ k : C, T^n = k • 1) ↔ 5 ∣ n := by
  let g : Matrices.GLTwo C := Matrix.GeneralLinearGroup.mk'' T (by rw [d.det_T]; exact isUnit_one)
  let f := QuotientGroup.mk' (Subgroup.center (Matrices.GLTwo C))
  have test (m : ℕ) : f g ^ m = 1 ↔ ∃ k : C, T^m = k • 1 := by
    rw [← map_pow]
    unfold f
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,
      Matrix.GeneralLinearGroup.mem_center_iff_val_eq_scalar]
    have h (c : C) : Matrix.scalar (Fin 2) c = c • (1 : Mat C) := by
      ext i j
      by_cases e : i = j <;> simp [Matrix.scalar_apply,e]
    rw [Units.val_pow_eq_pow_val]
    change (∃ c : C, Matrix.scalar (Fin 2) c = T^m) ↔ _
    simp only [h,eq_comm (a := T^m)]
  have he : f g ≠ 1 := by
    intro hg
    obtain ⟨k,hk⟩ := (test 1).mp (by rw [pow_one,hg])
    rw [pow_one] at hk
    have h := d.trace_RT
    rw [hk,mul_smul_comm,mul_one,Matrix.trace_smul,d.trace_R,smul_zero] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : orderOf (f g) = 5 :=
    orderOf_eq_prime ((test 5).mpr ⟨-1,by rw [d.fifth_T,neg_smul,one_smul]⟩) he
  rw [← test,← orderOf_dvd_iff_pow_eq_one,h5]

theorem at_prime (hp : 5 < p) (I : Ideal (Ring p)) [I.IsPrime]
    (hi : prime p ≤ I) (n : ℕ) : scalarAt I (L.T^n) ↔ 5 ∣ n := by
  have h : (prime p).radical ≤ I :=
    (Ideal.radical_mono hi).trans (le_of_eq (Ideal.IsPrime.radical (inferInstance : I.IsPrime)))
  rw [scalarAt_iff,map_pow]
  exact scalar_five (L.residue_pair hp I h) n

omit [Fact p.Prime] in
theorem word_power (n : ℕ) : L.word (List.replicate n false) = L.T^n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [List.replicate_succ,word,ih,pow_succ']; rfl

theorem at_square (hp : 5 < p) (n : ℕ) :
    scalarAt ((prime p).radical^2) (L.T^n) ↔ 5*p ∣ n := by
  have h : perm p (List.replicate n false) = Voltage.T p ^ n := by
    induction n with
    | zero => simp [perm]
    | succ n ih => rw [List.replicate_succ,perm,ih,pow_succ']; rfl
  rw [← L.word_power]
  exact (L.square_scalar hp _).trans (by rw [h,← orderOf_dvd_iff_pow_eq_one,(orders hp).2.2])

theorem order_drop (hp : 5 < p) :
    (∀ n, scalarAt ((prime p).radical^2) (L.T^n) ↔ 5*p ∣ n) ∧
    ∀ I : Ideal (Ring p), I.IsPrime → prime p ≤ I →
      ∀ n, scalarAt I (L.T^n) ↔ 5 ∣ n :=
  ⟨L.at_square hp,fun I _ hi => L.at_prime hp I hi⟩

end
end FourteenCovers.CyclotomicSquare.Lifts

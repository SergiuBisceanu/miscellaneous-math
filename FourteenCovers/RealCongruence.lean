import FourteenCovers.RealTrace
import FourteenCovers.OrderBasis
import FourteenCovers.PrimeOrders

/-!
## The whole square in the real trace order

For an ideal I of the real trace order, I times the matrix order is
the additive span of the words with coefficients in I. This definition
does not use a basis or a splitting of the order at a residue prime.
-/
namespace FourteenCovers.CyclotomicSquare.Lifts
open AxisMatrices FlagTable Voltage
noncomputable section

variable {p : ℕ} (L : Lifts p)

def part (I : Ideal (RealOrder p)) : AddSubmonoid (Mat (Ring p)) :=
  AddSubmonoid.closure {M | ∃ a : RealOrder p, a ∈ I ∧ ∃ w, M = a.val • L.word w}

def scalar (I : Ideal (RealOrder p)) (M : Mat (Ring p)) : Prop :=
  ∃ k : RealOrder p, M - k.val • 1 ∈ L.part I

def signed (I : Ideal (RealOrder p)) (M : Mat (Ring p)) : Prop :=
  M - 1 ∈ L.part I ∨ M - (-1) ∈ L.part I

theorem term {I : Ideal (RealOrder p)} (a : RealOrder p) (ha : a ∈ I) (w : Word) :
    a.val • L.word w ∈ L.part I :=
  AddSubmonoid.subset_closure ⟨a,ha,w,rfl⟩

theorem entries {I : Ideal (RealOrder p)} {M : Mat (Ring p)} (h : M ∈ L.part I)
    (i j : Fin 2) : M i j ∈ Ideal.map (realOrder p).val I := by
  induction h using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨a,ha,w,rfl⟩ := h
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (realOrder p).val ha)
  | zero => exact Ideal.zero_mem _
  | add M N _ _ hm hn => exact Ideal.add_mem _ hm hn

theorem scalar_entry {I : Ideal (RealOrder p)} {M : Mat (Ring p)} (h : L.scalar I M) :
    scalarAt (Ideal.map (realOrder p).val I) M := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k.val,L.entries hk⟩

theorem signed_scalar {I : Ideal (RealOrder p)} {M : Mat (Ring p)} (h : L.signed I M) :
    L.scalar I M := by
  rcases h with h | h
  · exact ⟨1,by simpa using h⟩
  exact ⟨-1,by simpa using h⟩

variable [Fact p.Prime]

theorem descend (hp : 5 < p) (w : Word) (s : ℤ)
    (h : congruent (L.word w) ((s : Ring p) • 1)) :
    L.word w - (s : Ring p) • 1 ∈ L.part ((realPrime p).radical^2) := by
  obtain ⟨a,b,c,d,hs,eq⟩ := L.order_congruence hp w s h
  have mem (u : Ring p) (hu : u ∈ ({a,b,c,d} : Set (Ring p))) (v : Word) :
      u • L.word v ∈ L.part ((realPrime p).radical^2) := by
    let x : RealOrder p := ⟨u,(hs u hu).1⟩
    exact L.term x ((contraction hp x).mp (hs u hu).2) v
  rw [eq]
  have h₀ := mem a (by simp) []
  have h₁ := mem b (by simp) [true]
  have h₂ := mem c (by simp) [false]
  have h₃ := mem d (by simp) [true,false]
  simp [word] at h₀ h₁ h₂ h₃
  exact add_mem (add_mem (add_mem h₀ h₁) h₂) h₃


theorem real_square (hp : 5 < p) (w : Word) :
    (perm p w = 1 ↔ L.signed ((realPrime p).radical^2) (L.word w)) ∧
    (perm p w = 1 ↔ L.scalar ((realPrime p).radical^2) (L.word w)) := by
  have signed_of : perm p w = 1 → L.signed ((realPrime p).radical^2) (L.word w) := by
    intro h
    rcases (L.square_sign hp w).mp h with h | h
    · left
      simpa using L.descend hp w 1 (by simpa using h)
    right
    simpa using L.descend hp w (-1) (by simpa using h)
  have of_scalar : L.scalar ((realPrime p).radical^2) (L.word w) → perm p w = 1 := by
    intro h
    have e := L.scalar_entry h
    rw [Ideal.map_pow,radical_extension hp] at e
    exact (L.square_scalar hp w).mp e
  exact ⟨⟨signed_of,of_scalar ∘ L.signed_scalar⟩,⟨L.signed_scalar ∘ signed_of,of_scalar⟩⟩

theorem square_period (hp : 5 < p) (n : ℕ) :
    L.scalar ((realPrime p).radical^2) (L.T^n) ↔ 5*p ∣ n := by
  rw [← L.word_power,← (L.real_square hp _).2,← L.square_scalar hp,L.word_power]
  exact L.at_square hp n

/-- At each prime of the real trace order the fifth power is already
a common sign. -/
theorem residue_fifth (hp : 5 < p) :
    L.T^5 - (-1) ∈ L.part (realPrime p).radical := by
  let x := realTrace p
  let g := x^2-x-1
  have hg : g ∈ (realPrime p).radical := by
    have hu : IsUnit ((z p)^2) := (primitive.isUnit (by omega : 10*p ≠ 0)).pow 2
    have e : Polynomial.aeval (z p) (Polynomial.cyclotomic 10 ℤ) = (z p)^2*g.val :=
      tenth_eval _ _ (root_inverse p)
    rw [← radical_contraction,radical hp,← (m p).unit_mul_mem_iff_mem hu,← e]
    exact Ideal.subset_span (by simp)
  have ha := L.term _ (Ideal.mul_mem_left _ (x^2+x-1) hg) [false]
  have hb := L.term _ (Ideal.mul_mem_left _ (-(x+1)) hg) []
  have e : L.T^5 - (-1) = ((x^2+x-1)*g).val • L.word [false] +
      ((-(x+1))*g).val • L.word [] := by
    have h : L.T^2 = x.val • L.T - 1 := (pow_two _).trans L.tt
    rw [fifth_power x.val (x.val^2-2) _ (by ring) h]
    simp only [word,Bool.false_eq_true,if_false,mul_one,g,Subalgebra.coe_mul,
      Subalgebra.coe_sub,Subalgebra.coe_pow,Subalgebra.coe_add,Subalgebra.coe_one,
      Subalgebra.coe_neg]
    module
  exact e.symm ▸ add_mem ha hb


omit [Fact p.Prime] in
theorem right_word {I : Ideal (RealOrder p)} {M : Mat (Ring p)}
    (h : M ∈ L.part I) (v : Word) : M * L.word v ∈ L.part I := by
  have prod (w : Word) : L.word (w ++ v) = L.word w * L.word v := by
    induction w with
    | nil => simp [word]
    | cons b w ih => simp only [List.cons_append,word,ih,mul_assoc]
  induction h using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨a,ha,w,rfl⟩ := h
    rw [smul_mul_assoc,← prod]
    exact L.term a ha _
  | zero => rw [zero_mul]; exact zero_mem _
  | add M N _ _ hm hn => rw [add_mul]; exact add_mem hm hn

omit [Fact p.Prime] in
theorem change_ideal {I J : Ideal (RealOrder p)} (hij : I ≤ J)
    {M : Mat (Ring p)} (h : M ∈ L.part I) (k : RealOrder p) :
    k.val • M ∈ L.part J := by
  induction h using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨a,ha,w,rfl⟩ := h
    rw [smul_smul]
    exact L.term (k*a) (J.mul_mem_left k (hij ha)) w
  | zero => rw [smul_zero]; exact zero_mem _
  | add M N _ _ hm hn => rw [smul_add]; exact add_mem hm hn

theorem residue_period (hp : 5 < p) (J : Ideal (RealOrder p)) [hJ : J.IsPrime]
    (hj : realPrime p ≤ J) (n : ℕ) : L.scalar J (L.T^n) ↔ 5 ∣ n := by
  have hj' : (realPrime p).radical ≤ J :=
    (Ideal.radical_mono hj).trans (le_of_eq hJ.radical)
  constructor
  · intro h
    let I := Ideal.map (realOrder p).val J
    have hi : (prime p).radical ≤ I := by
      rw [← radical_extension hp]
      exact Ideal.map_mono hj'
    have hne : I ≠ ⊤ := by
      intro he
      have hh := (contract_extended J 1).mp (by change _ ∈ I; rw [he]; trivial)
      exact hJ.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
    letI : Nontrivial (Ring p ⧸ I) := Ideal.Quotient.nontrivial hne
    have he := L.scalar_entry h
    rw [scalarAt_iff,map_pow] at he
    exact (scalar_five (L.residue_pair hp I hi) n).mp he
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact ⟨1,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      have e := L.right_word hs (List.replicate 5 false)
      rw [L.word_power] at e
      refine ⟨-s,?_⟩
      have h := add_mem e (L.change_ideal hj' (L.residue_fifth hp) s)
      rw [Nat.mul_succ,pow_add,Subalgebra.coe_neg]
      convert h using 1
      rw [sub_mul,smul_mul_assoc,one_mul,smul_sub]
      module

end
end FourteenCovers.CyclotomicSquare.Lifts

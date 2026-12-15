import FourteenCovers.ArithmeticComparison

/-! The projection to the square, with its two marked generators. The
target is the concrete permutation group on sixty flags with p sheets
above each flag. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open FlagTable Congruence
noncomputable section

def action (p : ℕ) : Letters →* Voltage.monodromy p :=
  FreeGroup.lift fun b => ⟨perm p [b], perm_mem p [b]⟩

theorem action_word (p : ℕ) (w : Word) : (action p (letters w)).val = perm p w := by
  induction w with
  | nil => simp [letters,Congruence.Residue.word,perm]
  | cons b w ih =>
    have step : letters (b::w) = FreeGroup.of b * letters w := by cases b <;> rfl
    have single : (action p (FreeGroup.of b)).val = perm p [b] := by
      rw [action,FreeGroup.lift_apply_of]
    rw [step,map_mul,Subgroup.coe_mul,single,ih,←perm_append]
    rfl

variable {p n : ℕ} [Fact p.Prime]

theorem action_onto (p : ℕ) [Fact p.Prime] : Function.Surjective (action p) := by
  intro g
  obtain ⟨w,hw⟩ := represent g.property
  exact ⟨letters w,Subtype.ext ((action_word p w).trans hw)⟩

theorem letters_append (u v : Word) : letters (u++v) = letters u * letters v :=
  Congruence.Residue.append r t u v

/-- In a finite image one positive word represents any given signed word. -/
theorem positive_word {H : Type*} [Group H] [Finite H] (φ : Letters →* H) (a : Letters) :
    ∃ w, φ (letters w) = φ a := by
  have ha : a ∈ Subgroup.closure {r,t} := by rw [generate]; exact Subgroup.mem_top _
  induction ha using Subgroup.closure_induction with
  | mem g h =>
    rcases (show g = r ∨ g = t from h) with rfl | rfl
    · exact ⟨[true],by simp [letters,Congruence.Residue.word]⟩
    · exact ⟨[false],by simp [letters,Congruence.Residue.word]⟩
  | one => exact ⟨[],rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨u,hu⟩ := hg
    obtain ⟨v,hv⟩ := hh
    exact ⟨u++v,by rw [letters_append,map_mul,map_mul,hu,hv]⟩
  | inv g _ hg =>
    obtain ⟨w,hw⟩ := hg
    have power (k : ℕ) : ∃ v, φ (letters v) = (φ g)^k := by
      induction k with
      | zero => exact ⟨[],by simp [letters,Congruence.Residue.word]⟩
      | succ k ih =>
        obtain ⟨v,hv⟩ := ih
        exact ⟨v++w,by rw [letters_append,map_mul,hv,hw,pow_succ]⟩
    obtain ⟨v,hv⟩ := power (orderOf (φ g) - 1)
    refine ⟨v, ?_⟩
    rw [hv,map_inv]
    apply mul_right_cancel (b := φ g)
    rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one,inv_mul_cancel]

abbrev GroupAt (hp : 5 < p) (hn : 2 ≤ n) := (pair hp hn).image
abbrev marked (hp : 5 < p) (hn : 2 ≤ n) := (pair hp hn).realization.q
abbrev F (hp : 5 < p) (hn : 2 ≤ n) := filtration (data hp hn) (pair hp hn).realization

theorem finite_group (hp : 5 < p) (hn : 2 ≤ n) : Finite (GroupAt hp hn) := by
  have hc := order hp hn
  have hp0 := (Fact.out : p.Prime).pos
  exact (Nat.card_pos_iff.mp (by rw [hc]; positivity : 0 < Nat.card (pair hp hn).image)).2

theorem word_ker (hp : 5 < p) (hn : 2 ≤ n) (w : Word) :
    marked hp hn (letters w) ∈ (F hp hn).P 2 ↔ action p (letters w) = 1 := by
  have e : marked hp hn (letters w) ∈ (F hp hn).P 2 ↔ perm p w = 1 :=
    (level_test hp hn (by decide : 1 ≤ 2) hn (standard p) w).symm.trans
      ((standard p).real_square hp w).2.symm
  rw [e, ← action_word]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem square_test (hp : 5 < p) (hn : 2 ≤ n) (a : Letters) :
    marked hp hn a ∈ (F hp hn).P 2 ↔ action p a = 1 := by
  letI := finite_group hp hn
  obtain ⟨w,h⟩ := positive_word ((marked hp hn).prod (action p)) a
  have h₁ : marked hp hn (letters w) = marked hp hn a := congrArg Prod.fst h
  have h₂ : action p (letters w) = action p a := congrArg Prod.snd h
  rw [← h₁, ← h₂, word_ker]

def squareMap (hp : 5 < p) (hn : 2 ≤ n) : GroupAt hp hn →* Voltage.monodromy p :=
  QuotientGroup.lift _ (action p) (by
    intro a ha
    apply (square_test hp hn a).mp
    have e : marked hp hn a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    rw [e]
    exact ((F hp hn).P 2).one_mem)

theorem squareMap_marked (hp : 5 < p) (hn : 2 ≤ n) (a : Letters) :
    squareMap hp hn (marked hp hn a) = action p a := rfl

theorem squareMap_word (hp : 5 < p) (hn : 2 ≤ n) (w : Word) :
    (squareMap hp hn (marked hp hn (letters w))).val = perm p w :=
  action_word p w

theorem squareMap_onto (hp : 5 < p) (hn : 2 ≤ n) :
    Function.Surjective (squareMap hp hn) := by
  intro g
  obtain ⟨a,rfl⟩ := action_onto p g
  exact ⟨marked hp hn a,rfl⟩

theorem squareMap_ker (hp : 5 < p) (hn : 2 ≤ n) :
    (squareMap hp hn).ker = (F hp hn).P 2 := by
  ext g
  obtain ⟨a,rfl⟩ := (pair hp hn).realization.onto g
  exact (square_test hp hn a).symm

/-- The arithmetic square as a marked quotient of every higher image. -/
def squareIso (hp : 5 < p) (hn : 2 ≤ n) :
    letI := normal (data hp hn) (pair hp hn).realization 2
    (GroupAt hp hn ⧸ level (data hp hn) (pair hp hn).realization 2) ≃* Voltage.monodromy p := by
  letI := normal (data hp hn) (pair hp hn).realization 2
  have hk : (squareMap hp hn).ker = level (data hp hn) (pair hp hn).realization 2 :=
    squareMap_ker hp hn
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (squareMap_onto hp hn))

end
end FourteenCovers.CyclotomicSquare.Arithmetic

import Mathlib.Algebra.Ring.Fin
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum.Prime

/-!
# Cyclic starting groups

The six direct starts have order `a * b`, where `a` is 8, 12, or 24, and
`b` is 43 or 49. The first factor contributes only involutions and the second
has cyclic unit group of order 42. Both extra starts first lead to order 1032.
-/

namespace GridTower.Units

noncomputable section

/-- A cyclic group of order `n` for positive `n`. -/
abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-- An elementary abelian group of rank `q` over the binary field. -/
abbrev E (q : ℕ) := Multiplicative (Fin q → ZMod 2)

def autUnits (n : ℕ) : MulAut (C n) ≃* (ZMod n)ˣ :=
  (MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n)

private def crtUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits

def crtCyclic {m n : ℕ} (h : m.Coprime n) :
    C (m * n) ≃* C m × C n :=
  (ZMod.chineseRemainder h).toAddEquiv.toMultiplicative.trans
    (MulEquiv.prodMultiplicative _ _)

def cyclicUnits {m n : ℕ} [NeZero m] (h : IsCyclic (ZMod m)ˣ)
    (hc : Nat.totient m = n) : (ZMod m)ˣ ≃* C n := by
  have he : Nat.card (ZMod m)ˣ = n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hc]
  rw [← he]
  exact (zmodCyclicMulEquiv h).symm

def twoBits : Multiplicative (ZMod 2 × ZMod 2) ≃* E 2 :=
  (RingEquiv.piFinTwo (fun _ => ZMod 2)).toAddEquiv.symm.toMultiplicative

private def prepend (q : ℕ) : C 2 × E q ≃* E (q + 1) :=
  let split : (Fin (q + 1) → ZMod 2) ≃+ ZMod 2 × (Fin q → ZMod 2) :=
    { (Fin.consEquiv (fun _ : Fin (q + 1) => ZMod 2)).symm with
      map_add' := fun _ _ => rfl }
  (split.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)).symm

private def unit8 : (ZMod 8)ˣ ≃* E 2 := by
  letI : IsKleinFour (ZMod 8)ˣ := by
    constructor
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    · have h : Monoid.exponent (ZMod 8)ˣ ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
      rcases Nat.prime_two.eq_one_or_self_of_dvd _ h with h1 | h2
      · have ht := Monoid.pow_exponent_eq_one (-1 : (ZMod 8)ˣ)
        rw [h1, pow_one] at ht
        exact absurd ht (by decide)
      · exact h2
  exact (Classical.choice IsKleinFour.nonempty_mulEquiv).trans twoBits

def unit3 : (ZMod 3)ˣ ≃* C 2 :=
  cyclicUnits (ZMod.isCyclic_units_prime (by decide)) (by decide)

private def unit12 : (ZMod 12)ˣ ≃* E 2 :=
  (crtUnits (m := 3) (n := 4) (by decide)).trans <|
    (unit3.prodCongr (cyclicUnits ZMod.isCyclic_units_four (n := 2) (by decide))).trans <|
      (MulEquiv.prodMultiplicative _ _).symm.trans twoBits

private def unit24 : (ZMod 24)ˣ ≃* E 3 :=
  (crtUnits (m := 3) (n := 8) (by decide)).trans <|
    (unit3.prodCongr unit8).trans (prepend 2)

private def unit43 : (ZMod 43)ˣ ≃* C 42 :=
  cyclicUnits (ZMod.isCyclic_units_prime (by decide)) (Nat.totient_prime (by decide : Nat.Prime 43))

private def unit49 : (ZMod 49)ˣ ≃* C 42 :=
  cyclicUnits (ZMod.isCyclic_units_of_prime_pow 7 (by decide) (by decide) 2)
    (Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1)

private def split42 : C 42 ≃* C 2 × C 3 × C 7 :=
  (crtCyclic (m := 2) (n := 21) (by decide)).trans <|
    (MulEquiv.refl _).prodCongr (crtCyclic (m := 3) (n := 7) (by decide))

def unitProduct {a b d : ℕ} (h : a.Coprime b)
    (e : (ZMod a)ˣ ≃* E d) (f : (ZMod b)ˣ ≃* C 42) :
    (ZMod (a * b))ˣ ≃* E (d + 1) × C 3 × C 7 :=
  (crtUnits h).trans <|
    (e.prodCongr (f.trans split42)).trans <|
      MulEquiv.prodAssoc.symm.trans <|
        (MulEquiv.prodComm.trans (prepend d)).prodCongr (MulEquiv.refl _)

def unit344 : (ZMod 344)ˣ ≃* E 3 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 8 43) unit8 unit43

def unit392 : (ZMod 392)ˣ ≃* E 3 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 8 49) unit8 unit49

def unit516 : (ZMod 516)ˣ ≃* E 3 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 12 43) unit12 unit43

def unit588 : (ZMod 588)ˣ ≃* E 3 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 12 49) unit12 unit49

def unit1032 : (ZMod 1032)ˣ ≃* E 4 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 24 43) unit24 unit43

def unit1176 : (ZMod 1176)ˣ ≃* E 4 × C 3 × C 7 :=
  unitProduct (by decide : Nat.Coprime 24 49) unit24 unit49

private theorem prime1033 : Nat.Prime 1033 := by norm_num

def unit1033 : (ZMod 1033)ˣ ≃* C 1032 :=
  cyclicUnits (ZMod.isCyclic_units_prime prime1033) (Nat.totient_prime prime1033)

def unit2066 : (ZMod 2066)ˣ ≃* C 1032 :=
  cyclicUnits ((ZMod.isCyclic_units_two_mul_iff_of_odd 1033 (by decide)).mpr
    (ZMod.isCyclic_units_prime prime1033)) (by
      rw [Nat.totient_mul (by decide : Nat.Coprime 2 1033), Nat.totient_prime Nat.prime_two,
        Nat.totient_prime prime1033])

def aut344 : MulAut (C 344) ≃* E 3 × C 3 × C 7 := (autUnits 344).trans unit344
def aut392 : MulAut (C 392) ≃* E 3 × C 3 × C 7 := (autUnits 392).trans unit392
def aut516 : MulAut (C 516) ≃* E 3 × C 3 × C 7 := (autUnits 516).trans unit516
def aut588 : MulAut (C 588) ≃* E 3 × C 3 × C 7 := (autUnits 588).trans unit588
def aut1032 : MulAut (C 1032) ≃* E 4 × C 3 × C 7 := (autUnits 1032).trans unit1032
def aut1176 : MulAut (C 1176) ≃* E 4 × C 3 × C 7 := (autUnits 1176).trans unit1176
def aut1033 : MulAut (C 1033) ≃* C 1032 := (autUnits 1033).trans unit1033
def aut2066 : MulAut (C 2066) ≃* C 1032 := (autUnits 2066).trans unit2066

def autAut1033 : MulAut (MulAut (C 1033)) ≃* E 4 × C 3 × C 7 :=
  (MulAut.congr aut1033).trans aut1032

def autAut2066 : MulAut (MulAut (C 2066)) ≃* E 4 × C 3 × C 7 :=
  (MulAut.congr aut2066).trans aut1032

end

end GridTower.Units

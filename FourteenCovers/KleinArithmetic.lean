import FourteenCovers.KleinMonodromy
import FourteenCovers.ArithmeticMonodromy

/-! The kernel on a generic polynomial fibre, at every depth. -/
namespace FourteenCovers.Klein.Branches
open CyclotomicSquare CyclotomicSquare.Arithmetic FlagTable
noncomputable section

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime] {ζ ω t : K}
    {hζ : IsPrimitiveRoot ζ p} {hω : IsPrimitiveRoot ω 5} (B : Branches t hζ hω)

def word : Word → Equiv.Perm (Roots p t)
  | [] => 1
  | g::v => (if g then B.R else B.T) * word v

variable [CharZero K] [IsAlgClosed K]

theorem factor (ht : t ≠ 0) (ht' : t ≠ 1) (hp : 5 < p) (hn : 2 ≤ n) :
    ∃ π : GroupAt hp hn →* Equiv.Perm (Roots p t),
      π.ker = (Arithmetic.F hp hn).P 2 ∧
      ∀ w, π (marked hp hn (letters w)) = B.word w := by
  obtain ⟨e,h⟩ := B.identify ht ht' hp
  let f := (Equiv.permCongrHom e).toMonoidHom
  let π := f.comp ((Voltage.monodromy p).subtype.comp (squareMap hp hn))
  refine ⟨π,?_,?_⟩
  · rw [← squareMap_ker hp hn]
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change f (squareMap hp hn x).val = 1 ↔ _
    have hi : Function.Injective f := (Equiv.permCongrHom e).injective
    rw [← map_one f,hi.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun he => by rw [he]; rfl⟩
  intro w
  change f (squareMap hp hn (marked hp hn (letters w))).val = _
  rw [squareMap_word]
  have hw (z) : e (perm p w z) = B.word w (e z) := by
    induction w with
    | nil => rfl
    | cons g v ih =>
      cases g
      · change e (Voltage.T p (perm p v z)) = B.T (B.word v (e z))
        rw [(h _).2.2,ih]
      · change e (Voltage.R p (perm p v z)) = B.R (B.word v (e z))
        rw [(h _).1,ih]
  apply Equiv.ext
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  change e (perm p w (e.symm (e z))) = _
  rw [e.symm_apply_apply,hw]

theorem congruence (ht : t ≠ 0) (ht' : t ≠ 1) (hp : 5 < p) (L : Lifts p) (w : Word) :
    (B.word w = 1 ↔ L.scalar (level p) (L.word w)) ∧
    (B.word w = 1 ↔ L.signed (level p) (L.word w)) := by
  obtain ⟨π,hπ,hm⟩ := B.factor ht ht' hp (le_refl 2)
  rw [← hm,← MonoidHom.mem_ker,hπ,square_test]
  have h : Arithmetic.action p (letters w) = 1 ↔ perm p w = 1 := by
    rw [← action_word]
    exact ⟨fun e => by rw [e]; rfl,fun h => Subtype.ext h⟩
  rw [h]
  exact ⟨((whole hp L).relations w).2,((whole hp L).relations w).1⟩

end
end FourteenCovers.Klein.Branches

import FourteenCovers.ArithmeticSigned

/-! Average over the order-five rotation fixing the chosen pole. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic
open Lifting FirstLayer FlagTable Coset Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)
attribute [local instance] Coset.rotation_normal

private theorem to_pole (v : V (GoldenSquare.B p)) (hv : v ≠ 0) :
    ∃ g : Rot hp hn, (axes hp hn).v.repr (ad hp hn g v) 0 ≠ 0 := by
  let e := (axes hp hn).v
  obtain ⟨i,hi⟩ : ∃ i, e.repr v i ≠ 0 := by
    by_contra! h
    exact hv (e.repr.injective (by ext j; simp [h]))
  obtain ⟨g,hg⟩ := turn_transitive hp hn (i,false) (0,false)
  have he : (e.coord 0).comp (ad hp hn g) = e.coord i := by
    apply e.ext
    intro j
    rw [LinearMap.comp_apply,Module.Basis.coord_apply,Module.Basis.coord_apply]
    change e.repr (ad hp hn g (vector hp hn (j,false))) 0 = _
    rw [← turn_vector]
    by_cases h : j = i
    · subst j
      rw [hg]
      change e.repr (e 0) 0 = _
      simp
    have ne : (turn hp hn g (j,false)).1 ≠ 0 := by
      intro eq
      have ht := turn_comm hp hn g (i,false)
      rw [hg] at ht
      cases hb : (turn hp hn g (j,false)).2
      · have hh : turn hp hn g (j,false) = (0,false) := Prod.ext eq hb
        exact h (congrArg Prod.fst ((turn hp hn g).injective (hh.trans hg.symm)))
      · have hh : turn hp hn g (j,false) = reverseEnd (0,false) := Prod.ext eq hb
        exact h (congrArg Prod.fst ((turn hp hn g).injective (hh.trans ht)))
    unfold vector
    split <;> simp [e,ne,h]
  exact ⟨g,fun h => hi ((DFunLike.congr_fun he v).symm.trans h)⟩

private theorem row :
    let E := axes hp hn
    E.t • E.v 0 = E.v 1 + E.v 2 + E.v 3 + E.v 4 + E.v 5 := by
  intro E
  have ht : axisMatrix E.v E.t = conference (ZMod p) :=
    ((generators hp hn).lift (pair hp hn).sign).data.frame.table
  rw [← E.v.sum_repr (E.t • E.v 0)]
  change (∑ i, axisMatrix E.v E.t 0 i • E.v i) = _
  rw [ht]
  simp [Axis,Fin.sum_univ_succ,conference,add_assoc]

private def spin := project hp hn (marked hp hn (FreeGroup.of false))

private def avg : Module.End (ZMod p) (V (GoldenSquare.B p)) :=
  let f := ad hp hn (spin hp hn)
  1 + f + f*f + f*(f*f) + f*(f*(f*f))

private theorem avg_axis (i : Axis) :
    avg hp hn ((axes hp hn).v i) =
      if i = 0 then (5 : ZMod p) • (axes hp hn).v 0
      else (axes hp hn).t • (axes hp hn).v 0 := by
  change avg hp hn (vector hp hn (i,false)) = _
  simp only [avg,spin,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    act_vector hp hn false]
  have h := row hp hn
  dsimp only at h
  rw [h]
  fin_cases i <;> simp [vector,advance,motion] <;> first | (rw [← show ((5 : ℕ) : ZMod p) = 5 by norm_num, Nat.cast_smul_eq_nsmul]; abel) | abel

theorem orbit_average (v : V (GoldenSquare.B p)) (hv : v ≠ 0) :
    ∃ a b : ZMod p, a ≠ 0 ∧ a • (axes hp hn).v 0 +
      b • ((axes hp hn).t • (axes hp hn).v 0) ∈
        Submodule.span (ZMod p) (Set.range fun g : Rot hp hn => ad hp hn g v) := by
  obtain ⟨g,hg⟩ := to_pole hp hn v hv
  let W := Submodule.span (ZMod p) (Set.range fun g : Rot hp hn => ad hp hn g v)
  let w := ad hp hn g v
  let c := (axes hp hn).v.repr w
  have hw : avg hp hn w ∈ W := by
    have mem (r : Rot hp hn) : ad hp hn r v ∈ W :=
      Submodule.subset_span (Set.mem_range_self r)
    simp only [avg,w,LinearMap.add_apply,
      ← Module.End.mul_apply,← map_mul]
    exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (mem _) (mem _)) (mem _)) (mem _)) (mem _)
  refine ⟨c 0 * 5,c 1 + c 2 + c 3 + c 4 + c 5,mul_ne_zero hg (Voltage.five_ne_zero hp),?_⟩
  have he : avg hp hn w = ∑ i, c i • avg hp hn ((axes hp hn).v i) := by
    simp only [← map_smul]
    rw [← map_sum]
    exact congrArg _ ((axes hp hn).v.sum_repr w).symm
  rw [he] at hw
  simpa [Axis,Fin.sum_univ_succ,avg_axis,add_smul,mul_smul,add_assoc] using hw

end
end FourteenCovers.CyclotomicSquare.Arithmetic

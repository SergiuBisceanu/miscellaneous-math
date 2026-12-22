import Clusters.Similarity
import Clusters.Position
import Clusters.Construction

noncomputable section
namespace Clusters.Hull

/-- The order is O,U,V,W,P,Q,R,∞. The final coordinate is a placeholder. -/
def marked (a b c : ℂ) : Fin 8 → ℂ :=
  let u := a+b
  let v := a+c
  let w := b+c
  ![0,u,v,w,v*w/(2*c),u*w/(2*b),u*v/(2*a),0]

theorem marked_eq (a b c : ℂ) (i : Fin 7) :
    marked a b c i.castSucc = construction a b c i := by
  fin_cases i <;> rfl

/-- Each row sends its own pole to infinity. The first four target
the reciprocal configuration and the last four the original one. -/
private def label : Fin 8 → Fin 8 → (Fin 8) := ![
  ![7,4,5,6,1,2,3,0], ![4,7,6,5,0,3,2,1],
  ![5,6,7,4,3,0,1,2], ![6,5,4,7,2,1,0,3],
  ![1,0,3,2,7,6,5,4], ![2,3,0,1,6,7,4,5],
  ![3,2,1,0,5,4,7,6], ![0,1,2,3,4,5,6,7]]

private theorem twice : ∀ p i, label p (label p i) = i := by decide +kernel

private def perm (p : Fin 8) : Equiv.Perm (Fin 8) :=
  ⟨label p, label p, twice p, twice p⟩

private def target (a b c : ℂ) (p : Fin 8) : Fin 8 → ℂ :=
  if p.val < 4 then marked a⁻¹ b⁻¹ c⁻¹ else marked a b c

private def shift (a b c : ℂ) (p : Fin 8) := target a b c p (label p 7)

private def factor (a b c : ℂ) (p : Fin 8) : ℂ :=
  let z := marked a b c
  if p = 0 then (a+b)*(a+c)*(b+c)/(2*a*b*c)
  else shift a b c p * (z p - z (![0,4,5,6,1,2,3,7] p))

set_option maxHeartbeats 6000000 in
private theorem products {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p i : Fin 8) (hp : p ≠ 7) (hi : i ≠ 7) (hip : i ≠ p) :
    (target a b c p (label p i) - shift a b c p) * (marked a b c i - marked a b c p)
      = factor a b c p := by
  let u := a+b
  let v := a+c
  let w := b+c
  let x := v*w/(2*c)
  let y := u*w/(2*b)
  let z := u*v/(2*a)
  let u' := a⁻¹+b⁻¹
  let v' := a⁻¹+c⁻¹
  let w' := b⁻¹+c⁻¹
  let x' := v'*w'/(2*c⁻¹)
  let y' := u'*w'/(2*b⁻¹)
  let z' := u'*v'/(2*a⁻¹)
  fin_cases p <;> fin_cases i <;>
    first | exact absurd rfl hp | exact absurd rfl hi | exact absurd rfl hip | skip
  case' «0».«1» => change (x' - 0) * (u - 0) = u*v*w/(2*a*b*c)
  case' «0».«2» => change (y' - 0) * (v - 0) = u*v*w/(2*a*b*c)
  case' «0».«3» => change (z' - 0) * (w - 0) = u*v*w/(2*a*b*c)
  case' «0».«4» => change (u' - 0) * (x - 0) = u*v*w/(2*a*b*c)
  case' «0».«5» => change (v' - 0) * (y - 0) = u*v*w/(2*a*b*c)
  case' «0».«6» => change (w' - 0) * (z - 0) = u*v*w/(2*a*b*c)
  case' «1».«0» => change (x' - u') * (0 - u) = u' * (u - x)
  case' «1».«2» => change (z' - u') * (v - u) = u' * (u - x)
  case' «1».«3» => change (y' - u') * (w - u) = u' * (u - x)
  case' «1».«4» => change (0 - u') * (x - u) = u' * (u - x)
  case' «1».«5» => change (w' - u') * (y - u) = u' * (u - x)
  case' «1».«6» => change (v' - u') * (z - u) = u' * (u - x)
  case' «2».«0» => change (y' - v') * (0 - v) = v' * (v - y)
  case' «2».«1» => change (z' - v') * (u - v) = v' * (v - y)
  case' «2».«3» => change (x' - v') * (w - v) = v' * (v - y)
  case' «2».«4» => change (w' - v') * (x - v) = v' * (v - y)
  case' «2».«5» => change (0 - v') * (y - v) = v' * (v - y)
  case' «2».«6» => change (u' - v') * (z - v) = v' * (v - y)
  case' «3».«0» => change (z' - w') * (0 - w) = w' * (w - z)
  case' «3».«1» => change (y' - w') * (u - w) = w' * (w - z)
  case' «3».«2» => change (x' - w') * (v - w) = w' * (w - z)
  case' «3».«4» => change (v' - w') * (x - w) = w' * (w - z)
  case' «3».«5» => change (u' - w') * (y - w) = w' * (w - z)
  case' «3».«6» => change (0 - w') * (z - w) = w' * (w - z)
  case' «4».«0» => change (u - x) * (0 - x) = x * (x - u)
  case' «4».«1» => change (0 - x) * (u - x) = x * (x - u)
  case' «4».«2» => change (w - x) * (v - x) = x * (x - u)
  case' «4».«3» => change (v - x) * (w - x) = x * (x - u)
  case' «4».«5» => change (z - x) * (y - x) = x * (x - u)
  case' «4».«6» => change (y - x) * (z - x) = x * (x - u)
  case' «5».«0» => change (v - y) * (0 - y) = y * (y - v)
  case' «5».«1» => change (w - y) * (u - y) = y * (y - v)
  case' «5».«2» => change (0 - y) * (v - y) = y * (y - v)
  case' «5».«3» => change (u - y) * (w - y) = y * (y - v)
  case' «5».«4» => change (z - y) * (x - y) = y * (y - v)
  case' «5».«6» => change (x - y) * (z - y) = y * (y - v)
  case' «6».«0» => change (w - z) * (0 - z) = z * (z - w)
  case' «6».«1» => change (v - z) * (u - z) = z * (z - w)
  case' «6».«2» => change (u - z) * (v - z) = z * (z - w)
  case' «6».«3» => change (0 - z) * (w - z) = z * (z - w)
  case' «6».«4» => change (y - z) * (x - z) = z * (z - w)
  case' «6».«5» => change (x - z) * (y - z) = z * (z - w)
  all_goals dsimp only [x,y,z,x',y',z',u,v,w,u',v',w']
  all_goals field_simp
  all_goals ring

private theorem factor_ne {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Distinct (marked a b c)) (p : Fin 8) (hp : p ≠ 7) : factor a b c p ≠ 0 := by
  have hn (i : Fin 8) (hi : i ≠ 7) (h0 : i ≠ 0) : marked a b c i ≠ 0 :=
    hz i 0 hi (by decide) h0
  have hu : a+b ≠ 0 := hn 1 (by decide) (by decide)
  have hv : a+c ≠ 0 := hn 2 (by decide) (by decide)
  have hw : b+c ≠ 0 := hn 3 (by decide) (by decide)
  unfold factor
  dsimp only
  split
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hc)
  next hp0 =>
    apply mul_ne_zero
    · have aux {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) : x⁻¹ + y⁻¹ ≠ 0 := by
        rw [show x⁻¹ + y⁻¹ = (x+y)/(x*y) by field_simp; ring]
        exact div_ne_zero hxy (mul_ne_zero hx hy)
      fin_cases p
      · exact absurd rfl hp0
      · exact aux ha hb hu
      · exact aux ha hc hv
      · exact aux hb hc hw
      · exact hn 4 (by decide) (by decide)
      · exact hn 5 (by decide) (by decide)
      · exact hn 6 (by decide) (by decide)
      · exact absurd rfl hp
    · apply sub_ne_zero.mpr
      refine hz _ _ hp ?_ ?_ <;> fin_cases p <;> first | decide | contradiction

/-- All eight choices of pole give one of the two pictures, up to direct
similarity. The image of the pole itself has no stored coordinate. -/
theorem views {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Distinct (marked a b c)) (p : Fin 8) :
    let w := if p.val < 4 then marked a⁻¹ b⁻¹ c⁻¹ else marked a b c
    ∃ (e : Equiv.Perm (Fin 8)) (m t : ℂ), e p = 7 ∧ m ≠ 0 ∧
      ∀ i, i ≠ p → w (e i) = m * view (marked a b c) p i + t := by
  by_cases hp : p = 7
  · subst p
    exact ⟨Equiv.refl _, 1, 0, rfl, one_ne_zero, by simp [view]⟩
  refine ⟨perm p, factor a b c p, shift a b c p, ?_, factor_ne ha hb hc hz p hp, ?_⟩
  · fin_cases p <;> rfl
  · intro i hip
    change target a b c p (label p i) = _
    rw [view, if_neg hp]
    by_cases hi : i = 7
    · subst i
      rw [if_pos rfl, mul_zero, zero_add]
      rfl
    · rw [if_neg hi, ← sub_eq_iff_eq_add, ← div_eq_mul_inv,
        eq_div_iff (sub_ne_zero.mpr (hz i p hi hp hip))]
      exact products ha hb hc p i hp hi hip

theorem nine {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Plane (marked a b c)) :
    degree (marked a b c) 7 + degree (marked a⁻¹ b⁻¹ c⁻¹) 7 = 9 := by
  have link (p : Fin 8) : degree (marked a b c) p =
      if p.val < 4 then degree (marked a⁻¹ b⁻¹ c⁻¹) 7 else degree (marked a b c) 7 := by
    obtain ⟨e, m, t, he, hm, h⟩ := views ha hb hc hz.1 p
    rw [chart_degree _ _ _ e he m t hm h]
    split <;> rfl
  have total := sum_degrees _ (general_of_plane hz)
  rw [Finset.sum_congr rfl (fun p _ => link p)] at total
  simp [Fin.sum_univ_succ] at total
  omega

/-- Reciprocal configurations are inequivalent, even allowing reflection. -/
theorem not_similar {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Plane (marked a b c)) :
    ¬ SimilarViews (marked a b c) (marked a⁻¹ b⁻¹ c⁻¹) := by
  intro h
  have unequal := similar_degree h
  have := nine ha hb hc hz
  omega

end Clusters.Hull

import FourteenCovers.ArithmeticEnds

/-! The twelve signed endpoints carry the actual conjugation action,
including the pole fixed by the fifth turn. Projecting their values
gives the action on the surviving quotient of any stabilizer. -/
namespace FourteenCovers.CyclotomicSquare.Arithmetic

open Lifting FirstLayer FlagTable Coset Square
noncomputable section

variable {p n : ℕ} [Fact p.Prime] (hp : 5 < p) (hn : 2 ≤ n)

attribute [local instance] Coset.rotation_normal

theorem rotation_word (g : Rot hp hn) :
    ∃ w, project hp hn (marked hp hn (letters w)) = g := by
  letI := finite_group hp hn
  obtain ⟨x,rfl⟩ := onto_project hp hn g
  obtain ⟨a,rfl⟩ := (pair hp hn).realization.onto x
  obtain ⟨w,hw⟩ := positive_word (marked hp hn) a
  exact ⟨w,congrArg (project hp hn) hw⟩

private def send (g : Rot hp hn) : EndPoint → EndPoint :=
  itinerary (rotation_word hp hn g).choose

private theorem send_vector (g : Rot hp hn) (x : EndPoint) :
    vector hp hn (send hp hn g x) = ad hp hn g (vector hp hn x) := by
  rw [send,← act_word,(rotation_word hp hn g).choose_spec]

private theorem send_mul (a b : Rot hp hn) (x : EndPoint) :
    send hp hn (a*b) x = send hp hn a (send hp hn b x) := by
  apply vector_injective hp hn
  rw [send_vector,send_vector,send_vector,map_mul,Module.End.mul_apply]

private theorem send_one (x : EndPoint) : send hp hn 1 x = x := by
  apply vector_injective hp hn
  rw [send_vector,map_one,Module.End.one_apply]

def turn : Rot hp hn →* Equiv.Perm EndPoint where
  toFun g := {
    toFun := send hp hn g
    invFun := send hp hn g⁻¹
    left_inv x := by rw [← send_mul, inv_mul_cancel, send_one]
    right_inv x := by rw [← send_mul, mul_inv_cancel, send_one]
  }
  map_one' := Equiv.ext (send_one hp hn)
  map_mul' a b := Equiv.ext (send_mul hp hn a b)

theorem turn_vector (g : Rot hp hn) (x : EndPoint) :
    vector hp hn (turn hp hn g x) = ad hp hn g (vector hp hn x) := send_vector hp hn g x

theorem turn_word (w : Word) (x : EndPoint) :
    turn hp hn (project hp hn (marked hp hn (letters w))) x = itinerary w x := by
  apply vector_injective hp hn
  rw [turn_vector,act_word]

theorem turn_transitive (x y : EndPoint) : ∃ g, turn hp hn g x = y := by
  let d := fun v => project hp hn (marked hp hn (letters (route v)))
  have he (v : EndPoint) : turn hp hn (d v) (0,false) = v :=
    (turn_word hp hn _ _).trans (reachable v)
  refine ⟨d y * (d x)⁻¹,?_⟩
  have hx : (turn hp hn (d x))⁻¹ x = (0,false) :=
    (turn hp hn (d x)).symm_apply_eq.mpr (he x).symm
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,hx,he]

theorem turn_comm (g : Rot hp hn) (x : EndPoint) :
    reverseEnd (turn hp hn g x) = turn hp hn g (reverseEnd x) := by
  apply vector_injective hp hn
  rw [vector_neg,turn_vector,turn_vector,vector_neg,map_neg]

variable (H : Subgroup (GroupAt hp hn))

theorem value (x : EndPoint) :
    signedValue (axes hp hn) (projV hp hn H) x = projV hp hn H (vector hp hn x) := by
  rcases x with ⟨i,_|_⟩ <;> simp [signedValue,vector]

def signedAction :
    SignedAction (rotations hp hn H) (rho hp hn H) (axes hp hn) (projV hp hn H) where
  turn := turn hp hn
  transitive := turn_transitive hp hn
  comm := turn_comm hp hn
  action j x := by
    rw [value,value,turn_vector,rho_apply]

theorem fixed_t :
    (signedAction hp hn H).turn (project hp hn (marked hp hn t)) (0,false) = (0,false) := by
  apply vector_injective hp hn
  change vector hp hn (turn hp hn (project hp hn (marked hp hn t)) (0,false)) = _
  rw [turn_vector,show t = FreeGroup.of false by rfl,act_vector]
  rfl

theorem pole_coeff :
    (F hp hn).coeff 1 (marked hp hn t ^ 5) = vector hp hn (0,false) := by
  let d := (generators hp hn).lift (pair hp hn).sign
  change (F hp hn).coeff 1 (marked hp hn t ^ 5) = d.data.frame.basis 0
  rw [Frame.basis_axis,Frame.axis,MatrixLayer.Data.chart]
  simpa [vectors,MatrixLayer.build] using d.fifth.2

theorem initial_value :
    signedValue (axes hp hn) (projV hp hn H) (0,false) =
      projV hp hn H ((F hp hn).coeff 1 (marked hp hn t ^ 5)) := by
  rw [value,pole_coeff]

theorem inertia_value (g : GroupAt hp hn) :
    signedValue (axes hp hn) (projV hp hn H)
      ((signedAction hp hn H).turn (project hp hn g) (0,false)) =
      projV hp hn H ((F hp hn).coeff 1 (g * marked hp hn t ^ 5 * g⁻¹)) := by
  rw [value]
  change projV hp hn H (vector hp hn (turn hp hn (project hp hn g) (0,false))) = _
  have hx : marked hp hn t ^ 5 ∈ (F hp hn).P 1 :=
    ((generators hp hn).lift (pair hp hn).sign).fifth.1
  rw [turn_vector,← pole_coeff,ad_coeff hp hn g _ hx]

end
end FourteenCovers.CyclotomicSquare.Arithmetic

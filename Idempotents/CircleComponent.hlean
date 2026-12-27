/- The component of the circle in the universe. -/
import Maps homotopy.circle
open eq equiv is_equiv sigma sigma.ops pi function trunc is_trunc is_conn circle int
namespace splitid
namespace circle_component

definition component [reducible] (A : Type₀) := ∥S¹ ≃ A∥
definition X := Σ A : Type₀, component A
definition b : X := ⟨S¹, tr erfl⟩

definition reach (z : X) : ∥b = z∥ :=
begin
  induction z with A h, induction h with d,
  exact tr (subtype_eq (ua d))
end

definition connected : is_conn 0 X :=
  is_conn_zero (tr b) (λ y z, tconcat (tinverse (reach y)) (reach z))

definition carrier_trunc (z : X) : is_trunc 1 z.1 :=
begin
  induction z with A h, induction h with d,
  exact is_trunc_equiv_closed 1 d _
end

definition paths (y z : X) : (y = z) ≃ (y.1 ≃ z.1) :=
  equiv.mk _ (@is_embedding_pr1 _ component _ y z) ⬝e eq_equiv_equiv _ _

definition two_type : is_trunc 2 X :=
begin
  apply is_trunc_succ_intro, intros y z,
  exact is_trunc_equiv_closed_rev 1 (paths y z)
    (@is_trunc_equiv 1 _ _ (carrier_trunc y) (carrier_trunc z))
end

/- A double loop is a homotopy from the identity to itself. -/
definition read (z : X) : two z ≃ (Π x : z.1, x = x) :=
  eq_equiv_fn_eq (paths z z) idp idp ⬝e
    equiv.mk _ (is_equiv_ap_to_fun erfl erfl) ⬝e pi.eq_equiv_homotopy id id

definition read_con (z : X) (l m : two z) (x : z.1) :
  read z (l ⬝ m) x = read z l x ⬝ read z m x :=
  ap (λ p, ap10 p x)
    (ap02 to_fun (ap_con (paths z z) l m) ⬝ ap_con to_fun _ _) ⬝ ap10_con _ _ x

definition read_transport {y z : X} (p : y = z) (l : two y) (x : y.1) :
  read z (transport two p l) (paths y z p x) = ap (paths y z p) (read y l x) :=
by induction p; exact (ap_id _)⁻¹

/- Evaluation at the base point is an equivalence since circle loops commute. -/
definition evaluation : (Π x : S¹, x = x) ≃ (circle.base = circle.base) :=
begin
  refine circle_pi_equiv (λ x, x = x) ⬝e _,
  apply sigma_equiv_of_is_contr_right, intro p,
  apply is_contr_of_inhabited_prop,
  { apply eq_pathover, apply square_of_eq, exact con_comm_base _ _ },
  { apply is_trunc_pathover }
end

definition double_loops : two b ≃ ℤ :=
  read b ⬝e evaluation ⬝e base_eq_base_equiv

definition double_mul (l m : two b) :
  double_loops (l ⬝ m) = double_loops l + double_loops m :=
  ap base_eq_base_equiv (read_con b l m circle.base)
    ⬝ encode_con (read b l circle.base) (read b m circle.base)

definition double_inv (l : two b) : double_loops l⁻¹ = -double_loops l :=
begin
  symmetry, apply algebra.neg_eq_of_add_eq_zero,
  exact (double_mul l l⁻¹)⁻¹ ⬝ ap double_loops (con.right_inv l)
end

definition no_neg {z : ℤ} (h : -z = z) : z = 0 :=
begin
  cases z with n n,
  { cases n with n, reflexivity, cases h },
  { cases h }
end

definition torsion_free (l : two b) (h : l = l⁻¹) : l = idp :=
begin
  apply inj double_loops,
  exact no_neg ((double_inv l)⁻¹ ⬝ ap double_loops h⁻¹)
end

/- The reflection of the circle negates winding numbers. -/
definition reflect : S¹ → S¹ := circle.elim circle.base loop⁻¹
definition reflect_loop : ap reflect loop = loop⁻¹ := elim_loop _ _

definition involution (x : S¹) : reflect (reflect x) = x :=
begin
  induction x,
  { reflexivity },
  { apply eq_pathover_id_right, apply square_of_eq,
    exact idp_con _ ⬝ (ap_compose reflect reflect loop ⬝ ap02 reflect reflect_loop
      ⬝ ap_inv reflect loop ⬝ inverse2 reflect_loop ⬝ inv_inv _)⁻¹ }
end

definition reversal : S¹ ≃ S¹ := equiv.MK reflect reflect involution involution

definition reflect_power (z : ℤ) :
  ap reflect (power loop z) = power loop (-z) :=
begin
  apply rec_nat_on z,
  { reflexivity },
  { intros n h,
    exact ap02 reflect (power_con loop n)⁻¹ ⬝ ap_con reflect _ _
      ⬝ concat2 h reflect_loop ⬝ power_con_inv loop _
      ⬝ ap (power loop) (neg_succ n)⁻¹ },
  { intros n h,
    exact ap02 reflect (ap (power loop) (neg_nat_succ n) ⬝ (power_con_inv loop _)⁻¹)
      ⬝ ap_con reflect _ _ ⬝ concat2 h (ap_inv reflect loop ⬝ inverse2 reflect_loop ⬝ inv_inv _)
      ⬝ power_con loop _ ⬝ ap (power loop)
        (neg_pred (-(int.of_nat n)))⁻¹ ⬝ ap (λ a : ℤ, power loop (-a)) (neg_nat_succ n)⁻¹ }
end

definition winding (p : circle.base = circle.base) :
  base_eq_base_equiv (ap reflect p) = -base_eq_base_equiv p :=
begin
  let d := base_eq_base_equiv,
  exact ap (λ q, d (ap reflect q)) (to_left_inv d p)⁻¹
    ⬝ ap d (reflect_power (d p)) ⬝ to_right_inv d (-d p)
end

/- Under univalence the reflection gives a loop in X. -/
definition action (p : b = b) (l : two b) (d : S¹ ≃ S¹) (h : paths b b p = d) :
  read b (transport two p l) (d circle.base) = ap d (read b l circle.base) :=
by induction h; exact read_transport p l circle.base

definition reflection : Σ p : b = b, Π l : two b, transport two p l = l⁻¹ :=
begin
  let p := to_inv (paths b b) reversal,
  refine ⟨p, _⟩, intro l,
  apply inj double_loops,
  exact ap base_eq_base_equiv (action p l reversal (to_right_inv (paths b b) reversal))
    ⬝ winding (read b l circle.base) ⬝ (double_inv l)⁻¹
end

end circle_component
end splitid

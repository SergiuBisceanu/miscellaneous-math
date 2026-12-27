/- The cyclic group of order three and squaring on its Eilenberg–Mac Lane spaces. -/
import Pre homotopy.EM types.fin
open eq equiv is_equiv function pointed is_conn is_trunc trunc trunc_index algebra
open nat (succ)
namespace splitid
namespace thirds

definition C : AbGroup := AbGroup.mk (fin 3) (@fin.madd_is_ab_group 2)

definition nonzero : ¬is_contr C :=
begin
  intro c3,
  have p : 0 = succ 0, from ap fin.val (@eq_of_is_contr _ c3 (fin.zero 2) (fin.succ (fin.zero 1))),
  cases p
end

/- Doubling is its own inverse modulo three. -/
definition four (i : ℕ) : i + i + (i + i) = i + i * (succ (succ (succ 0))) :=
by rewrite [*nat.mul_succ, nat.mul_zero, nat.zero_add, *add.assoc]

definition quadruple (x : fin 3) :
  fin.madd (fin.madd x x) (fin.madd x x) = x :=
begin
  apply fin.eq_of_veq,
  rewrite [*fin.val_madd, nat.mod_add_mod, nat.add_mod_mod],
  let i := fin.val x,
  exact ap (λ a : ℕ, a % 3) (four i) ⬝ nat.add_mul_mod_self i i 3 ⬝ fin.val_mod x
end

definition twice (x : fin 3) := fin.madd x x

definition push {A B : Type} (e : A ≃ B) (f : A → A) (g : B → B)
  (h : Π x, e (f x) = g (e x)) (u : is_equiv f) : is_equiv g :=
  @is_equiv.cancel_right _ _ _ e _ g
    (is_equiv_of_equiv_of_homotopy (equiv.mk f u ⬝e e) h)

definition double : is_equiv twice :=
  adjointify twice twice quadruple quadruple

definition move {A B : Type*} (e : A ≃* B)
  (h : is_equiv (λ l : Ω A, l ⬝ l)) : is_equiv (λ l : Ω B, l ⬝ l) :=
  push (equiv_of_pequiv (loop_pequiv_loop e)) _ _ (λ x, ap1_con e x x) h

/- Looping the square map gives the square map on the next loop space. -/
definition diagonal {A : Type} {x : A} {p q : x = x} (l : p = q) :
  ap (λ z : x = x, z ⬝ z) l = l ◾ l :=
by induction l; reflexivity

definition ap_square (A : Type*) (l : Ω (Ω A)) :
  ap (λ z : Ω A, z ⬝ z) l = l ⬝ l :=
  diagonal l ⬝ con2_eq_rl l l ⬝ (whisker_right_idp l ◾ whisker_left_idp2 l)

definition lift (A : Type*) (h : is_conn 0 (Ω A))
  (u : is_equiv (λ l : Ω (Ω A), l ⬝ l)) : is_equiv (λ l : Ω A, l ⬝ l) :=
begin
  let f := λ l : Ω A, l ⬝ l,
  refine @is_equiv_of_is_equiv_ap1_of_is_equiv_trunc _ _ f _ (is_equiv_of_is_contr _ h h),
  intro a,
  induction merely_of_minus_one_conn (@is_conn_eq -1 (Ω A) pt a h) with p,
  induction p,
  exact is_equiv.homotopy_closed _ (λ l, (idp_con (ap f l) ⬝ ap_square A l)⁻¹) u
end

/- The induction works for any abelian group on which doubling is invertible. -/
definition power (G : AbGroup) (d : is_equiv (λ x : G, x * x)) (n : ℕ) :
  is_equiv (λ l : Ω (EM.EM G (succ n)), l ⬝ l) :=
begin
  induction n with n ih,
  { exact push (equiv_of_pequiv (EM.loop_EM1 G)) _ _ (λ x, @EM.resp_mul G x x) d },
  { apply lift,
    { exact @is_conn_of_le _ _ _ (zero_le_of_nat n)
        (@is_conn_loop _ _ (EM.is_conn_EM_succ G (succ n))) },
    { exact move (EM.loop_EM G (succ n))⁻¹ᵉ* ih } }
end

end thirds
end splitid

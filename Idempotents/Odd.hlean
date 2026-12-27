/- A section detected by parity in the loop group. -/
import Top types.int.hott homotopy.connectedness
open eq equiv is_equiv sigma sigma.ops pi function is_trunc is_conn trunc pointed int algebra sum

namespace splitid
namespace odd

definition twice_add (a b : ℤ) : a + b + (a + b) = a + a + (b + b) :=
  by rewrite [-add.assoc, add.right_comm a b a, add.assoc (a+a)]

definition twice_succ (a : ℤ) : succ a + succ a = succ (succ (a + a)) :=
  by rewrite [↑int.succ, twice_add, -add.assoc]

definition parity (z : ℤ) := Σ a : ℤ, (a + a = z) ⊎ (succ (a + a) = z)

definition parity_next (z : ℤ) (p : parity z) : parity (succ z) :=
begin
  induction p with a h, induction h with e e,
  { exact ⟨a, inr (ap succ e)⟩ },
  { exact ⟨succ a, inl (twice_succ a ⬝ ap succ e)⟩ }
end

definition parity_prev (z : ℤ) (p : parity z) : parity (pred z) :=
begin
  induction p with a h, induction h with e e,
  { refine ⟨pred a, inr _⟩,
    apply inj int.equiv_succ,
    refine (twice_succ (pred a))⁻¹ ⬝ _,
    exact ap (λ u : ℤ, u+u) (succ_pred a) ⬝ e ⬝ (succ_pred z)⁻¹ },
  { exact ⟨a, inl ((pred_succ (a+a))⁻¹ ⬝ ap pred e)⟩ }
end

definition parity_all (z : ℤ) : parity z :=
  int.rec_nat_on z ⟨0, inl idp⟩
    (λ n h, parity_next _ h)
    (λ n h, transport parity (neg_nat_succ n)⁻¹ (parity_prev _ h))

definition no_half (a : ℤ) : a+a ≠ 1 :=
begin
  cases a with n n,
  { cases n with n,
    { exact int.zero_ne_one },
    { intro h, have g : nat.succ n + nat.succ n = (1 : ℕ), from int.of_nat.inj h,
      rewrite nat.succ_add at g, cases g } },
  { intro h, cases h }
end

definition double_inj (a b : ℤ) (h : a+a = b+b) : a = b :=
begin
  have p : (a + -b) + (a + -b) = 0, by rewrite [twice_add, h, -neg_add_rev, add.right_inv],
  have q : -(a + -b) = a + -b, from neg_eq_of_add_eq_zero p,
  have no_neg : Π z : ℤ, -z = z → z = 0,
    begin intro z e, cases z with n n,
      { cases n with n, reflexivity, cases e },
      { cases e }
    end,
  exact add_right_cancel (no_neg _ q ⬝ (add.right_inv b)⁻¹)
end

section
variables {A : Type} (t : A)

/- No orientation is part of the definition. -/
definition Odd := Σ l : t = t, ¬ (Σ h : t = t, h ⬝ h = l)
definition Law (y : A) (a : Odd t → t = y) :=
  Π (u v : Odd t) (h : t = t), h ⬝ h ⬝ v.1 = u.1 → h ⬝ a v = a u
definition Cone := Σ (y : A) (a : Odd t → t = y), Law t y a
variables (e : (t = t) ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m)
include mul

definition anchor : Odd t :=
begin
  refine ⟨to_inv e 1, _⟩,
  intro h, exact no_half (e h.1) ((mul h.1 h.1)⁻¹ ⬝ ap e h.2 ⬝ to_right_inv e 1)
end

definition coordinate (u : Odd t) : Σ a : ℤ, succ (a+a) = e u.1 :=
begin
  induction parity_all (e u.1) with a r, induction r with p p,
  { exfalso, apply u.2,
    refine ⟨to_inv e a, _⟩, apply inj e,
    exact mul _ _ ⬝ ap (λ z : ℤ, z+z) (to_right_inv e a) ⬝ p },
  { exact ⟨a,p⟩ }
end

definition arm (u : Odd t) := to_inv e (coordinate t e mul u).1

definition at_anchor (u : Odd t) :
    arm t e mul u ⬝ arm t e mul u ⬝ (anchor t e mul).1 = u.1 :=
begin
  apply inj e, let p := coordinate t e mul u,
  exact mul _ _ ⬝ ap011 (λ z w : ℤ, z+w)
    (mul _ _ ⬝ ap (λ z : ℤ, z+z) (to_right_inv e p.1)) (to_right_inv e 1) ⬝ p.2
end

definition compatible : Law t t (arm t e mul) :=
begin
  intro u v h r, apply inj e,
  let p := coordinate t e mul u, let q := coordinate t e mul v,
  have d : succ (e h + q.1 + (e h + q.1)) = succ (p.1+p.1),
    from ap succ (twice_add (e h) q.1) ⬝ add.assoc (e h + e h) (q.1 + q.1) 1
      ⬝ ap011 (λ z w : ℤ, z+w) (mul h h)⁻¹ q.2
      ⬝ (mul _ _)⁻¹ ⬝ ap e r ⬝ p.2⁻¹,
  exact mul h _ ⬝ ap (λ z, e h + z) (to_right_inv e q.1)
    ⬝ double_inj _ _ (inj int.equiv_succ d) ⬝ (to_right_inv e p.1)⁻¹
end
end

section
variables {A : Type} (t : A)

definition move_arms (c : Σ a, Law t t a) {y : A} (p : t = y) (u : Odd t) :
    (transport (λ z, Σ a, Law t z a) p c).1 u = c.1 u ⬝ p :=
  by induction p; reflexivity

definition law_prop {y : A} (a : Odd t → t = y) (s : is_set (t = y)) :
    is_prop (Law t y a) :=
  by apply is_trunc_pi

/- A choice of generator suffices to contract all cones, since the path
   indexed by that generator determines every other path. -/
definition unique (e : (t = t) ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m) :
    is_contr (Cone t) :=
begin
  let c := (⟨arm t e mul, compatible t e mul⟩ : Σ a, Law t t a),
  apply is_contr.mk (⟨t,c⟩ : Cone t), intro z, induction z with y d,
  let p := d.1 (anchor t e mul),
  have s : is_set (t = y), from is_trunc_equiv_closed 0 (equiv_eq_closed_right t p)
    (is_trunc_equiv_closed_rev 0 e _),
  apply sigma_eq p, apply pathover_of_tr_eq,
  apply sigma_eq (eq_of_homotopy (λ u, move_arms t c p u ⬝
    d.2 u (anchor t e mul) (arm t e mul u) (at_anchor t e mul u))),
  apply is_prop.elimo, apply law_prop, exact s
end
end

section
variables {X : Type} {P : X → Type} (t : Π x, P x)
definition L [reducible] (x : X) := t x = t x
definition F [reducible] (x : X) := Odd (t x)

definition forget_odd {x y : X} (p : x = y) (u : F t x) :
    (transport (F t) p u).1 = transport (L t) p u.1 :=
  by induction p; reflexivity

definition stable (a : Π x, F t x → L t x) {x y : X} (p : x = y) (u : F t x) :
    a y (transport (F t) p u) = transport (L t) p (a x u) :=
  by induction p; reflexivity

/- Reflection sends u to its inverse. Any global path from the unit to
   the vertex of the cone would express this odd loop as a square. -/
definition impossible (b : X) (p : b = b)
    (inv : Π l : L t b, transport (L t) p l = l⁻¹)
    (u : F t b) (c : Π x, Σ a, Law (t x) (t x) a) : empty :=
begin
  let v := transport (F t) p u, let a := λ x, (c x).1,
  have r : v.1 = u.1⁻¹, from forget_odd t p u ⬝ inv u.1,
  have s : a b v = (a b u)⁻¹, from stable t a p u ⬝ inv (a b u),
  have q : u.1 ⬝ u.1 ⬝ v.1 = u.1,
    from whisker_left _ r ⬝ con_inv_cancel_right _ _,
  have h : u.1 ⬝ (a b u)⁻¹ = a b u,
    from whisker_left u.1 s⁻¹ ⬝ (c b).2 u v u.1 q,
  exact u.2 ⟨a b u, whisker_right (a b u) h⁻¹ ⬝ inv_con_cancel_right _ _⟩
end

definition family (b : X) (conn : is_conn 0 X) (e : L t b ≃ ℤ)
    (mul : Π l m, e (l ⬝ m) = e l + e m) (x : X) : Cone (t x) :=
begin
  apply center',
  induction merely_of_minus_one_conn (@is_conn_eq -1 X b x conn) with p,
  induction p, exact unique (t b) e mul
end

definition another_section (b : X) (conn : is_conn 0 X) (e : L t b ≃ ℤ)
    (mul : Π l m, e (l ⬝ m) = e l + e m)
    (rev : Σ p : b = b, Π l : L t b, transport (L t) p l = l⁻¹) :
    Σ s : Π x, P x, s ≠ t :=
begin
  let d := family t b conn e mul,
  refine ⟨λ x, (d x).1, _⟩, intro q,
  apply impossible t b rev.1 rev.2 (anchor (t b) e mul),
  exact λ x, transport (λ z, Σ a, Law (t x) z a) (apd10 q x) (d x).2
end

definition obstruction (b : X) (conn : is_conn 0 X) (e : L t b ≃ ℤ)
    (mul : Π l m, e (l ⬝ m) = e l + e m)
    (rev : Σ p : b = b, Π l : L t b, transport (L t) p l = l⁻¹) :
    ¬ is_contr (Π x, P x) :=
  let s := another_section t b conn e mul rev in
  λ h, s.2 (@eq_of_is_contr _ h s.1 t)
end

theorem odd_section (k : ℕ) {X : Type} (b : X) (conn : is_conn 0 X)
    (e : top (nat.succ k) b ≃ ℤ) (mul : Π l m, e (l ⬝ m) = e l + e m)
    (rev : Σ p : b = b, Π l : top (nat.succ k) b, transport (top (nat.succ k)) p l = l⁻¹) :
    ¬ is_contr (Π x : X, top k x) :=
  obstruction (λ x : X, Point (Ω[nat.succ (nat.succ k)] (pointed.Mk x))) b conn e mul rev

end odd
end splitid

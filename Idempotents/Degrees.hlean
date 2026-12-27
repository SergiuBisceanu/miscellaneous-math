import AllDegrees Cover PairCover Thirds IdentityTest Odd
open eq equiv is_equiv function sigma sigma.ops pi is_trunc is_conn trunc pointed fiber
open nat (succ)
open trunc_index
namespace splitid

/- Least truncation degree, including the bottom degree -2. -/
definition Least {A B : Type} (f : A → B) (n : ℕ₋₂) :=
  is_trunc_fun n f × (Π d : ℕ₋₂, is_trunc_fun d f → n ≤ d)

definition least_bottom {A B : Type} {f : A → B}
    (h : is_trunc_fun -2 f) : Least f -2 :=
  prod.mk h (λ d t, minus_two_le d)

definition split_index (d : ℕ₋₂) : Π n : ℕ₋₂, (d ≤ n) ⊎ (n.+1 ≤ d) :=
begin
  induction d with d ih,
  { intro n, exact sum.inl (minus_two_le n) },
  { intro n, induction n with n h,
    { exact sum.inr (succ_le_succ (minus_two_le d)) },
    { induction ih n with hp hp,
      { exact sum.inl (succ_le_succ hp) },
      { exact sum.inr (succ_le_succ hp) } } }
end

definition least_step {A B : Type} {f : A → B} (n : ℕ₋₂)
    (h : is_trunc_fun (n.+1) f) (fail : ¬is_trunc_fun n f) : Least f (n.+1) :=
begin
  refine prod.mk h _, intro d t,
  induction split_index d n with l l,
  { exfalso, exact fail (λ y, is_trunc_of_le _ l (t y)) },
  { exact l }
end

namespace components

theorem sharp (k : ℕ) : Least (@i (X k)) (index k) :=
begin
  cases k with n,
  { exact least_bottom (before 0) },
  { exact least_step (index n) (before (succ n)) (λ h, odd.odd_section n
      (b (succ n)) (connected (succ n)) (top_loops (succ n)) (top_mul (succ n))
      (reflection (succ n)) (identity_test n h)) }
end

theorem integral (n : ℕ₋₂) :
    Least (@i (X (add_two n))) n × Least (@i (extra (X (add_two n)))) (n.+1) :=
begin
  let k := add_two n,
  let P := λ d : ℕ₋₂, Least (@i (X k)) d × Least (@i (extra (X k))) (d.+1),
  exact transport P (sub_two_add_two n)
    (prod.mk (sharp k) (least_step (index k) (after_upper k) (after k)))
end
end components

namespace jump

definition maximal (r : ℕ) (Z : pType.{0}) (c : is_conn (succ r) (Ω Z))
    (t : is_trunc (succ (succ r)) (Ω Z)) (h : ¬is_trunc (succ r) (Ω Z))
    (s : is_equiv (λ l : two (Point (Ω Z)), l ⬝ l)) :
    is_conn 0 (pairs.X Z) × is_trunc (succ (succ r)) (pairs.X Z) ×
    (¬is_trunc (succ r) (pairs.X Z)) ×
    is_equiv (@i (pairs.X Z)) × Least (@i (extra (pairs.X Z))) (index (succ r)) :=
begin
  let g := pairs.u Z, let cov := pairs.cover Z,
  let tc := upper_type g cov r t, let lb := lower_type g cov r h,
  let rev := reflection g cov (pairs.swap Z),
  let eqv := cover_equivalence g cov r idp c t s rev,
  refine prod.mk (connected g cov r idp c) (prod.mk tc (prod.mk lb
    (prod.mk (@is_equiv_of_is_contr_fun _ _ _ eqv) _))),
  exact least_step (index r)
    (iff.mpr (quasi_classification (index (succ r)) (pairs.X Z)) tc)
    (λ low, lb (iff.mp (quasi_classification (index r) (pairs.X Z)) low))
end



/- The construction works for any nonzero abelian group with invertible doubling. -/
open algebra
theorem divisible (G : AbGroup.{0}) (nz : ¬is_contr G)
    (double : is_equiv (λ a : G, a * a)) (r : ℕ) :
    let Z := EM.EM G (succ (succ (succ r))) in
    is_conn 0 (pairs.X Z) × is_trunc (succ (succ r)) (pairs.X Z) ×
    (¬is_trunc (succ r) (pairs.X Z)) ×
    is_equiv (@i (pairs.X Z)) × Least (@i (extra (pairs.X Z))) (index (succ r)) :=
begin
  let Z := EM.EM G (succ (succ (succ r))),
  apply maximal r Z,
  { exact @is_conn_loop _ _ (EM.is_conn_EM_succ G (succ (succ r))) },
  { exact @is_trunc_loop _ _ (EM.is_trunc_EM G (succ (succ (succ r)))) },
  { intro h, apply nz,
    let d := EM.loopn_EMadd1 G (succ (succ r)) ⬝e* loopn_succ_in (succ (succ r)) Z,
    exact is_contr_equiv_closed_rev (equiv_of_pequiv d)
      (@is_contr_loop_of_is_trunc (succ (succ r)) (Ω Z) h) },
  { exact thirds.move (loop_pequiv_loop (EM.loop_EM G (succ (succ r))) ⬝e*
      EM.loop_EM G (succ r))⁻¹ᵉ* (thirds.power G double r) }
end

theorem arbitrary_jumps (r : ℕ) :
    Σ A : Type₁, is_conn 0 A × is_trunc (succ (succ r)) A × (¬is_trunc (succ r) A) ×
      is_equiv (@i A) × Least (@i (extra A)) (index (succ r)) :=
  ⟨pairs.X (EM.EM thirds.C (succ (succ (succ r)))),
    divisible thirds.C thirds.nonzero thirds.double r⟩

end jump

end splitid

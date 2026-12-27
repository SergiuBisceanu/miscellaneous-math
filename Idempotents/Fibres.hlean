/- The two fibres for the sequential definition of Idem. -/
import Local Quasi

open eq equiv fiber sigma sigma.ops pi function sum
namespace splitid

universe variable u
variables {X : Type.{u}}

/- Cancel the last copy of H in its naturality square. -/
definition natural {Y : Type.{u}} (g : Y → Y) (H : g ~ id) (y : Y) :
  ap g (H y) = H (g y) :=
  eq.cancel_right (H y) (ap_con_eq_con_ap H (H y) ⬝ whisker_left _ (ap_id (H y)))

definition preSplit [reducible] (r : Retr X) : Pre X :=
  let a : X → r.1 := r.2.1 in
  let s : r.1 → X := r.2.2.1 in
  let h : Π y, a (s y) = y := r.2.2.2 in
  ⟨underlying r, λ x, ap s (h (a x))⟩

definition coherence (r : Retr X) : J (preSplit r) :=
begin
  induction r with Y d, induction d with a d, induction d with s H, intro x,
  let p := H (a x),
  exact ap_compose s a (ap s p) ⬝
    ap02 s ((ap_compose a s p)⁻¹ ⬝ natural (a ∘ s) H (a x))
end

definition U [reducible] (j : Π r : Retr X, J (preSplit r)) (r : Retr X) : Quasi X :=
  ⟨preSplit r, j r⟩

definition piQ [reducible] (q : Quasi X) : Pre X := q.1
definition endQ [reducible] (q : Quasi X) := q.1.1

section
variables (j : Π r : Retr X, J (preSplit r))
          (v : Quasi X → Retr X) (hv : Π q, underlying (v q) = endQ q)
definition q0 (b : X) := U j (unitSplit b)
definition proj0 := first (U j ∘ v)
include hv

definition pre_fiber (b : X) :
  fiber (piQ ∘ proj0 j v) (piQ (q0 j b)) ≃ two b :=
  local_fiber_over (U j) v endQ (λ r, idp) hv b piQ pr1 (λ q, idp)
    (piQ (q0 j b)) idp ⬝e decode b

definition quasi_fiber (b : X) :
  fiber (proj0 j v) (q0 j b) ≃ fiber (diag : two b → X → two b) (diag idp) :=
  local_fiber (U j) v endQ (λ r, idp) hv b (q0 j b) idp ⬝e
    diagonal_model (λ z, j (unitSplit z)) b

definition quasi_pointed (b : X) :
  fiber (proj0 j v) (q0 j b) ≃ (Σ h : X → three b, h b = idp) :=
  quasi_fiber j v hv b ⬝e diagonal_fiber b (idpath (idpath b))
end

end splitid

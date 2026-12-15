import FourteenCovers.CosetLayer

/-!
## The all-level test with the signed orbit criterion

Use the quotient by the first coefficients of the projected stabilizer.
The nonresidual input is a finite diagram of deck actions and inertia
on cycles. Its sources, fibres and symmetries supply both Euler counts,
including the exact fixed-point calculation in rank one.
-/

namespace FourteenCovers.Coset
open AllLevels Congruence Lifting AxisMatrices

noncomputable section

variable {L : Type} [Group L] [Finite L]
  {A B C E I : Type*} [CommRing A] [CommRing B] [CommRing C] [Group E]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B]
  (D : RingData A B) (M : L →* Mat A) (hd : ∀ a, (M a).det = 1)
  (T : Generators D (projective M hd) p) (f : A →+* C) (H : Subgroup L)

/-- The coefficient quotient is constructed from H, independently of
any inference about the genus or the minimal level. -/
abbrev firstQuotient (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] :=
  quotient p (filtration D (projective M hd)) (H.map (projective M hd).q) D.length

abbrev space (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] :=
  Survivors p (filtration D (projective M hd)) (H.map (projective M hd).q) D.length

variable {H} {Rot J : Type*} [Group Rot] [IsSimpleGroup Rot] [Finite Rot]
  [Group J] [Finite J] {q : Square.RotationImage Rot J}
  {ρ : J →* Module.End (ZMod p) (space D M hd H p)}
  (s : Square.SignedAction q ρ (axes D M hd T) (firstQuotient D M hd H p))

/-- The diagram is required only when some first coefficient survives. -/
abbrev Intermediate :=
  firstQuotient D M hd H p ≠ 0 →
    Diagram s (triple T.r T.t)
      (action ((level D (projective M hd) 1).comap (projective M hd).q))
      (action ((squareSubgroup M hd f H).comap (projective M hd).q))

def fromDiagram (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z)
    (gen : Subgroup.closure {T.r,T.t} = ⊤) (hp : 7 ≤ p)
    (faith : Function.Injective ρ) (geom : Intermediate D M hd T f s) :
    SquareData (filtration D (projective M hd)) (squareSubgroup M hd f H)
      (axes D M hd T) (firstQuotient D M hd H p) p (Nat.card s.Orbits) (Nat.card J)
      (genus (triple T.r T.t) ((squareSubgroup M hd f H).comap (projective M hd).q)) := by
  haveI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  have size : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  exact Diagram.ofNonzero geom _ _ size hp faith (product _ _) (generate _ _ gen)
    (klein D M hd T gen)
    (square_layer p (filtration D (projective M hd)) D.length (H.map (projective M hd).q)
      (reduction M f) (reduction_ker D M f hd T.square_r hf) (down D _ 1))

variable [Fintype I] {N : I → Type*} [∀ i, Group (N i)] {K : I → Subgroup L}
  {π : L →* E} {ψ : ∀ i, L →* N i}

/-- Coset formulation of the classification. A surviving axis is an
axis whose image in the explicit quotient by the first coefficients
is nonzero. A single kernel orbit must meet every surviving axis. -/
theorem sphere_action_iff (hf : ∀ x, f x = 0 ↔ ∃ z, x = D.π^2 * z)
    (gen : Subgroup.closure {T.r,T.t} = ⊤)
    (blocks : Blocks K π ψ) (bounds : ∀ i, ¬ K i ≤ H.normalCore → Test H (triple T.r T.t))
    (hπ : ∀ x, M x = 1 → π x = 1) (hs : T.r^2 ∈ H) (hp : 7 ≤ p)
    (faith : Function.Injective ρ) (geom : Intermediate D M hd T f s) :
    genus (triple T.r T.t) H = 0 ↔ (∀ i, K i ≤ H.normalCore) ∧
      level D (projective M hd) 2 ≤ H.map (projective M hd).q ∧
      (level D (projective M hd) 1 ≤ H.map (projective M hd).q ∨ s.reachesAxes) := by
  haveI : Module.Finite (ZMod p) B := Module.finite_of_finrank_pos (by rw [T.rank]; decide)
  let a := fromDiagram D M hd T f s hf gen hp faith geom
  rw [sphere_iff D M hd T f hf gen blocks bounds hπ hs (by omega) a, ← s.two_iff (D.two p)]
  refine and_congr_right (fun _ => and_congr_right fun h₂ => ?_)
  by_cases h : level D (projective M hd) 1 ≤ H.map (projective M hd).q
  · exact iff_of_true (.inl h) (.inl h)
  rw [or_iff_right h,or_iff_right h]
  refine ⟨And.right,fun hb => ⟨?_,hb⟩⟩
  have he : squareSubgroup M hd f H = H.map (projective M hd).q :=
    Subgroup.comap_map_eq_self (by rw [reduction_ker D M f hd T.square_r hf]; exact h₂)
  have hn : ¬ level D (projective M hd) 1 ≤ squareSubgroup M hd f H := by rw [he]; exact h
  exact ((a.geometry hn).two_points hb).1

end
end FourteenCovers.Coset

import TriangularFiniteness.SuccessiveOrbits

/-!
From a subgroup of a product of projective matrix groups containing the
special factors to the group-theoretic inputs of the orbit construction.
Representatives need not give a homomorphism to a general linear group.
-/

namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset Local

namespace MatrixTools

variable {R : Type} [CommRing R]

def idm : Mat R := ⟨1,0,0,1⟩
def scale (u : R) (A : Mat R) : Mat R := ⟨u*A.a,u*A.b,u*A.c,u*A.d⟩

theorem assoc (A B C : Mat R) : (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [Mat.mul, Mat.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem det_mul (A B : Mat R) : (A.mul B).det = A.det * B.det := by
  simp only [Mat.det,Mat.mul]; ring

theorem id_left (A : Mat R) : idm.mul A = A := by simp [idm,Mat.mul]
theorem id_right (A : Mat R) : A.mul idm = A := by simp [idm,Mat.mul]

theorem inv_exists (T : Mat R) (ht : IsUnit T.det) :
    ∃ B, T.mul B = idm ∧ B.mul T = idm := by
  obtain ⟨u,hu⟩ := ht.exists_right_inv
  refine ⟨scale u T.adj, ?_, ?_⟩ <;>
    simp only [scale,Mat.mul,Mat.adj,idm,Mat.mk.injEq] <;> unfold Mat.det at hu <;>
    refine ⟨?_,?_,?_,?_⟩ <;> first | ring1 | linear_combination hu

/-- An invertible representative acts on the concrete SL₂ by conjugation.
    Its determinant need not be a square. -/
theorem conjugator (T : Mat R) (ht : IsUnit T.det) :
    ∃ φ : SL R ≃* SL R, ∀ s, T.mul s.val = (φ s).val.mul T := by
  obtain ⟨B,h₁,h₂⟩ := inv_exists T ht
  have hd (X Y : Mat R) (h : X.mul Y = idm) (s : SL R) :
      ((X.mul s.val).mul Y).det = 1 := by
    rw [det_mul,det_mul,s.det,mul_one,← det_mul,h]
    simp [idm,Mat.det]
  let f (s : SL R) : SL R := ⟨_,hd T B h₁ s⟩
  let g (s : SL R) : SL R := ⟨_,hd B T h₂ s⟩
  have h (s) : T.mul s.val = (f s).val.mul T := by
    change T.mul _ = ((T.mul _).mul B).mul T
    rw [assoc (T.mul _) B, h₂,id_right]
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_mul' := ?_ },h⟩
  · intro s
    apply SL.inj
    change (B.mul (f s).val).mul T = _
    rw [assoc,← h,← assoc,h₂,id_left]
  · intro s
    apply SL.inj
    change (T.mul ((B.mul s.val).mul T)).mul B = _
    rw [← assoc T,← assoc T B,h₁,id_left,assoc,h₁,id_right]
  · intro x y
    apply SL.inj
    change (T.mul (x.val.mul y.val)).mul B = (f x).val.mul ((T.mul y.val).mul B)
    rw [← assoc (f x).val, ← assoc (f x).val, ← h,← assoc T x.val]

theorem normalize_square (A : Mat R) (ha : IsUnit A.det) :
    ∃ (s : SL R) (u : Rˣ), s.val = scale (u : R) (A.mul A) := by
  obtain ⟨a,ha⟩ := ha
  have hs : (scale (↑a⁻¹ : R) (A.mul A)).det = 1 := by
    calc
      _ = ((↑a⁻¹ : R) * A.det)^2 := by simp only [Mat.det,scale,Mat.mul]; ring
      _ = _ := by rw [← ha]; simp
  exact ⟨⟨_,hs⟩,a⁻¹,rfl⟩

end MatrixTools

open MatrixTools

variable {G J : Type} [Group G]

/-- Matrix coordinates in a projective group. Only the displayed laws of
    projectivization are required, so each local group may use its own
    model of PGL. The class function is used only on invertible matrices. -/
structure Place (G : Type) [Group G] where
  R : Type
  [ring : CommRing R]
  [finite : Fintype R]
  [nontrivial : Nontrivial R]
  V : Depth R
  size : Fintype.card R = V.q ^ V.e
  P : Type
  [group : Group P]
  cls : Mat R → P
  id : cls idm = 1
  mul : ∀ A B, IsUnit A.det → IsUnit B.det → cls (A.mul B) = cls A * cls B
  scalar : ∀ (u : Rˣ) (A : Mat R), IsUnit A.det → cls (scale (u : R) A) = cls A
  proj : G →* P
  T : G → Mat R
  unit : ∀ g, IsUnit (T g).det
  rep : ∀ g, cls (T g) = proj g

attribute [instance] Place.ring Place.finite Place.nontrivial Place.group

/-- A faithful joint projective representation and containment of each
    supported special group. No conjugation or exponent hypothesis. -/
structure Full (P : J → Place G) : Prop where
  faithful : ∀ g h : G, (∀ j, (P j).proj g = (P j).proj h) → g = h
  supported : ∀ k (s : SL (P k).R), ∃ g : G,
    (P k).proj g = (P k).cls s.val ∧ ∀ j, j ≠ k → (P j).proj g = 1

end
end TriangularFiniteness.ProductAction

namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset Local MatrixTools

variable {G J : Type} [Group G]

private theorem special_unit {R : Type} [CommRing R] (s : SL R) :
    IsUnit s.val.det := by rw [s.det]; exact isUnit_one

namespace Full

variable {P : J → Place G} (H : Full P)

def element (k : J) (s : SL (P k).R) := (H.supported k s).choose

theorem at_place (k : J) (s : SL (P k).R) :
    (P k).proj (H.element k s) = (P k).cls s.val := (H.supported k s).choose_spec.1

theorem away (k : J) (s : SL (P k).R) (j : J) (h : j ≠ k) :
    (P j).proj (H.element k s) = 1 := (H.supported k s).choose_spec.2 j h

/-- Faithfulness makes the supported elements into homomorphic images
    of the actual determinant-one groups. -/
def inc (k : J) : SL (P k).R →* G where
  toFun := H.element k
  map_one' := by
    apply H.faithful
    intro j
    rw [map_one]
    by_cases h : j = k
    · subst j
      rw [H.at_place]
      exact (P k).id
    exact H.away _ _ _ h
  map_mul' := by
    intro x y
    apply H.faithful
    intro j
    rw [map_mul]
    by_cases h : j = k
    · subst j
      rw [H.at_place,H.at_place,H.at_place]
      exact (P k).mul _ _ (special_unit x) (special_unit y)
    rw [H.away _ _ _ h,H.away _ _ _ h,H.away _ _ _ h,one_mul]

/-- Conjugation by a representative of g realizes the automorphism on
    each supported special factor, even in the presence of scalar kernels. -/
def coord (k : J) : Coordinate G where
  R := (P k).R
  V := (P k).V
  size := (P k).size
  inc := H.inc k
  T := (P k).T
  unit := (P k).unit
  conj g := (conjugator _ ((P k).unit g)).choose
  twists g := (conjugator _ ((P k).unit g)).choose_spec
  transport := by
    intro g s
    let u := (conjugator _ ((P k).unit g)).choose s
    have hu : ((P k).T g).mul s.val = u.val.mul ((P k).T g) :=
      (conjugator _ ((P k).unit g)).choose_spec s
    change H.element k u * g = g * H.element k s
    apply H.faithful
    intro j
    rw [map_mul,map_mul]
    by_cases h : j = k
    · subst j
      rw [H.at_place,H.at_place,← (P k).rep,
        ← (P k).mul _ _ (special_unit u) ((P k).unit g),
        ← (P k).mul _ _ ((P k).unit g) (special_unit s),hu]
    rw [H.away _ _ _ h,H.away _ _ _ h,one_mul,mul_one]

/-- Normalize the square by one inverse determinant. -/
theorem square_at (k : J) (g : G) : ∃ s, (P k).proj (H.element k s) = (P k).proj (g*g) := by
  obtain ⟨s,u,hs⟩ := normalize_square _ ((P k).unit g)
  refine ⟨s,?_⟩
  have hd : IsUnit (((P k).T g).mul ((P k).T g)).det := by
    rw [det_mul]
    exact ((P k).unit g).mul ((P k).unit g)
  rw [H.at_place,hs,(P k).scalar u _ hd,(P k).mul _ _ ((P k).unit g) ((P k).unit g),
    (P k).rep,map_mul]

/-- Assemble the supported squares, eliminating determinant classes.
    There is no assumption concerning the number of such classes. -/
theorem square [Fintype J] (g : G) :
    g*g ∈ Subgroup.closure (⋃ k, Set.range (H.coord k).inc) := by
  let S := Subgroup.closure (⋃ k, Set.range (H.coord k).inc)
  have aux (s : Finset J) : ∃ x ∈ S, ∀ j, (P j).proj x =
      if j ∈ s then (P j).proj (g*g) else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,S.one_mem,fun j => by simp⟩
    | @insert k s hk ih =>
      obtain ⟨x,hx,h⟩ := ih
      obtain ⟨u,hu⟩ := H.square_at k g
      have hm : H.element k u ∈ S :=
        Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨k,u,rfl⟩)
      refine ⟨H.element k u * x,S.mul_mem hm hx,?_⟩
      intro j
      rw [map_mul,h]
      by_cases hj : j = k
      · subst j; simp [hk,hu]
      simp [H.away _ _ _ hj,hj]
  obtain ⟨x,hx,h⟩ := aux univ
  have he : x = g*g := H.faithful _ _ (fun j => by simpa using h j)
  exact he ▸ hx

end Full
end
end TriangularFiniteness.ProductAction

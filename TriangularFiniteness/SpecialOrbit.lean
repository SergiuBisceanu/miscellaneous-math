import TriangularFiniteness.OrbitQuotient

/-! The determinant-one group on a single nontrivial orbit. -/
namespace TriangularFiniteness.ProductAction
noncomputable section
open scoped Classical
open Finset Local

def SL (R : Type) [CommRing R] := {M : Mat R // M.det = 1}

namespace SL

variable {R : Type} [CommRing R]

def val (g : SL R) : Mat R := g.1

theorem det (g : SL R) : g.val.det = 1 := g.2

theorem inj : Function.Injective (val (R := R)) := fun _ _ h => Subtype.ext h

instance [Fintype R] : Fintype (SL R) := by
  let f (g : SL R) := (g.val.a,g.val.b,g.val.c,g.val.d)
  have h : Function.Injective f := by
    rintro ⟨⟨a,b,c,d⟩,_⟩ ⟨⟨e,i,j,k⟩,_⟩ he
    simp [f,val] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
  exact Fintype.ofInjective f h

instance : Group (SL R) where
  one := ⟨⟨1,0,0,1⟩, by simp [Mat.det]⟩
  mul x y := ⟨x.val.mul y.val, by
    calc
      _ = x.val.det * y.val.det := by simp only [Mat.det,Mat.mul]; ring
      _ = _ := by rw [det,det,one_mul]⟩
  inv x := ⟨x.val.adj, by
    calc
      _ = x.val.det := by simp only [Mat.adj,Mat.det]; ring
      _ = _ := det x⟩
  one_mul x := inj (show (Mat.mk 1 0 0 1).mul x.val = x.val by simp [Mat.mul])
  mul_one x := inj (show x.val.mul (Mat.mk 1 0 0 1) = x.val by simp [Mat.mul])
  mul_assoc x y z := by
    apply inj
    change (x.val.mul y.val).mul z.val = x.val.mul (y.val.mul z.val)
    simp only [Mat.mul, Mat.mk.injEq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  inv_mul_cancel x := by
    apply inj
    change x.val.adj.mul x.val = Mat.mk 1 0 0 1
    rw [← det x]
    simp only [Mat.mul, Mat.adj, Mat.det, Mat.mk.injEq]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

def U (x : R) : SL R := ⟨Mat.u x, by simp [Mat.det, Mat.u]⟩
def L (x : R) : SL R := ⟨⟨1,0,x,1⟩, by simp [Mat.det]⟩
def D (a : Rˣ) : SL R := ⟨⟨a,0,0,↑a⁻¹⟩, by simp [Mat.det]⟩
def W : SL R := ⟨⟨0,-1,1,0⟩, by simp [Mat.det]⟩

theorem U_zero : U (0 : R) = 1 := rfl
theorem U_add (x y : R) : U (x+y) = U x * U y := by
  apply inj
  change Mat.u _ = (Mat.u x).mul (Mat.u y)
  simp [Mat.u,Mat.mul,add_comm]

theorem conjugate (x : R) : L x = W * U (-x) * W⁻¹ := by
  apply inj
  change (L x).val = (W.val.mul (Mat.u (-x))).mul W.val.adj
  simp [L,W,val,Mat.u,Mat.mul,Mat.adj]

theorem scale (a : Rˣ) (x : R) :
    U ((a : R)^2 * x) * D a = D a * U x := by
  apply inj
  change (Mat.u _).mul (D a).val = (D a).val.mul (Mat.u x)
  simp [D,val,Mat.u,Mat.mul]
  calc
    _ = (a : R) * x * ((a : R) * ↑a⁻¹) := by ring
    _ = _ := by simp

/-- If the lower left entry is a unit we can use just three unipotents. -/
private theorem decompose (g : SL R) (hc : IsUnit g.val.c) :
    ∃ x y, g = U x * L g.val.c * U y := by
  obtain ⟨v,hv⟩ := hc.exists_right_inv
  refine ⟨(g.val.a-1)*v,(g.val.d-1)*v,inj ?_⟩
  change g.val = ((Mat.u _).mul (L g.val.c).val).mul (Mat.u _)
  have hg := g.det
  generalize g.val = A at *
  obtain ⟨a,b,c,d⟩ := A
  simp only [Mat.det,Mat.mul,Mat.u,L,val,Mat.mk.injEq] at *
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -(a-1)*hv
  · have hb : b = (a*d-1)*v := by linear_combination -v*hg - b*hv
    rw [hb]
    linear_combination -(a-1)*(d-1)*v*hv
  · ring
  · linear_combination -(d-1)*hv

variable [Fintype R] [Nontrivial R]

/-- Every nontrivial transitive action sees some upper unipotent. -/
theorem generated (V : Depth R) {H : Type} [Group H] (f : SL R →* H)
    (hu : ∀ t, f (U t) = 1) (g : SL R) : f g = 1 := by
  have hl (t) : f (L t) = 1 := by rw [conjugate,map_mul,map_mul,hu,map_inv]; simp
  have hgen (z : SL R) (hz : IsUnit z.val.c) : f z = 1 := by
    obtain ⟨x,y,h⟩ := decompose z hz
    rw [h,map_mul,map_mul,hu,hu,hl]; simp
  by_cases hc : IsUnit g.val.c
  · exact hgen g hc
  have ha : IsUnit g.val.a := by
    rw [V.isUnit_iff_zero] at hc ⊢
    by_contra hn
    have h := V.sub (g.val.a * g.val.d) (g.val.b * g.val.c)
    change _ ≤ V.v g.val.det at h
    rw [det, (V.isUnit_iff_zero 1).mp isUnit_one, V.mul, V.mul] at h
    have := V.le g.val.a
    omega
  have hw : f W = 1 := hgen W (show IsUnit (1 : R) from isUnit_one)
  have h : f (W * g) = 1 := hgen _ (by
    change IsUnit (W.val.mul g.val).c
    simpa [W,val,Mat.mul] using ha)
  simpa [map_mul,hw] using h

end SL
end
end TriangularFiniteness.ProductAction

namespace TriangularFiniteness.ProductAction.SL
open scoped Classical
open Finset Local
noncomputable section

variable {R : Type} [CommRing R] [Fintype R] [Nontrivial R]

/-- Pack unit squares with pairwise invertible differences. The ball bound
    gives the required number even without choosing a residue field. -/
theorem square_pack (V : Depth R) (size : Fintype.card R = V.q ^ V.e) :
    ∃ S : Finset Rˣ, S.Nonempty ∧ V.q ≤ 1 + 2 * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit ((a : R)^2 - (b : R)^2) := by
  let good (S : Finset Rˣ) :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit ((a : R)^2 - (b : R)^2)
  let T := univ.filter good
  have one : {1} ∈ T := by simp [T,good]
  obtain ⟨S,hS,hmax⟩ := T.exists_max_image card ⟨_,one⟩
  have hs : good S := (mem_filter.mp hS).2
  have h1 := hmax _ one
  rw [card_singleton] at h1
  refine ⟨S, card_pos.mp h1, ?_, hs⟩
  let B (x : R) := univ.filter fun y => ¬ IsUnit (y-x)
  have hc (x) : (B x).card ≤ V.q ^ (V.e-1) := by
    apply V.ball x
    intro y hy
    exact Nat.pos_of_ne_zero (fun e => (mem_filter.mp hy).2 ((V.isUnit_iff_zero _).mpr e))
  let C (a : Rˣ) := B a ∪ B (-a)
  have sub : univ ⊆ B 0 ∪ S.biUnion C := by
    intro x _
    by_cases h : IsUnit x
    · obtain ⟨a,rfl⟩ := h
      by_contra hn
      have ha (b) (hb : b ∈ S) : IsUnit ((a : R)^2 - (b : R)^2) := by
        have hm : (a : R) ∉ C b := fun he => hn (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,he⟩))
        simp [C,B] at hm
        rw [sq_sub_sq,IsUnit.mul_iff]
        exact ⟨hm.2,hm.1⟩
      have hn' : a ∉ S := by
        intro he
        have := ha a he
        simp at this
      have ht : insert a S ∈ T := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        intro b hb c hcm hbc
        rcases mem_insert.mp hb with he | hb'
        · subst b
          exact ha c ((mem_insert.mp hcm).resolve_left (Ne.symm hbc))
        rcases mem_insert.mp hcm with he | hc'
        · subst c
          rw [← neg_sub]
          exact (ha b hb').neg
        exact hs _ hb' _ hc' hbc
      have := hmax _ ht
      rw [card_insert_of_notMem hn'] at this
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by simpa using h⟩)
  let M := V.q ^ (V.e-1)
  have hcard : (S.biUnion C).card ≤ S.card * (2*M) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ S, 2*M := by
        apply sum_le_sum
        intro a _
        refine (card_union_le _ _).trans ?_
        rw [two_mul]
        exact Nat.add_le_add (hc _) (hc _)
      _ = _ := by simp
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (hc 0) hcard))
  rw [card_univ, size] at h
  have hq := V.hq
  have he : 0 < V.e := by
    by_contra hn
    exact one_ne_zero (V.end_depth 1 (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M by unfold M; positivity)
  calc
    _ = V.q ^ V.e := by unfold M; rw [← pow_succ',Nat.sub_add_cancel he]
    _ ≤ _ := h
    _ = _ := by unfold M; ring

/-- Apply the letter count to a concrete SL₂ action. -/
theorem min_size (V : Depth R) (size : Fintype.card R = V.q ^ V.e)
    {X : Type} [Fintype X] [MulAction (SL R) X]
    (move : ∃ g : SL R, ∃ x : X, g • x ≠ x) :
    V.q + 1 ≤ 2 * Fintype.card X := by
  let f := MulAction.toPermHom (SL R) X
  have hv : ∃ t, ∃ x, f (U t) x ≠ x := by
    by_contra! h
    obtain ⟨g,x,hx⟩ := move
    have hg : f g = 1 := generated V f (fun t => Equiv.ext (h t)) g
    exact hx (DFunLike.congr_fun hg x)
  obtain ⟨t,x,hx⟩ := hv
  obtain ⟨S,hne,hq,hs⟩ := square_pack V size
  haveI : Nonempty S := hne.to_subtype
  have hh := orbit_size (fun r => f (U r)) (fun a : S => f (D a))
    (fun a : S => Units.mulLeft (a.val^2))
    (by intro z; change f (U 0) z = z; rw [U_zero,map_one]; rfl)
    (by intro r s z; change f (U (r+s)) z = _; rw [U_add,map_mul]; rfl)
    (by
      intro i r z
      change f (U ((↑(i.val^2) : R)*r)) (f (D i) z) = f (D i) (f (U r) z)
      rw [Units.val_pow_eq_pow_val, ← Equiv.Perm.mul_apply, ← map_mul, scale, map_mul]
      rfl)
    (by
      intro i j hij r s he
      apply (hs i i.property j j.property (fun e => hij (Subtype.ext e))).mul_right_injective
      change ((↑(i.val^2) : R) * r - ↑(j.val^2) * r) =
        ((↑(i.val^2) : R) * s - ↑(j.val^2) * s) at he
      simpa only [Units.val_pow_eq_pow_val, sub_mul] using he)
    x t hx
  rw [Fintype.card_coe] at hh
  omega

end
end TriangularFiniteness.ProductAction.SL

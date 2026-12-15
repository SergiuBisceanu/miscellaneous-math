import TriangularFiniteness.RetainedProper
import TriangularFiniteness.TheoremB

/-! A connected marked permutation action with retained projective
orders. The genus is computed from its cycles. -/
namespace TriangularFiniteness.TheoremA
open Reduction Retained ProductAction
noncomputable section
open scoped Classical

structure Triple (G J : Type) [Group G] extends Family G J where
  n : ℕ
  pos : 0 < n
  π : G →* Equiv.Perm (Fin n)
  gen : Fin 3 → G
  s : Fin 3 → ℕ
  lower : ∀ i, 2 ≤ s i
  hyp : (∑ i, 1 / (s i : ℝ)) < 1
  sign : π z = 1
  retained : ∀ j i, orderOf (toFamily.proj j (gen i)) = s i
  product : gen 0 * gen 1 * gen 2 = 1 ∨ gen 0 * gen 1 * gen 2 = z
  power : ∀ i, gen i ^ s i = 1 ∨ gen i ^ s i = z
  connected : Connected fun i => π (gen i)

namespace Triple
variable {G J : Type} [Group G] (A : Triple G J)

def t (i : Fin 3) := A.π (A.gen i)
def group := Subgroup.closure (Set.range A.t)
def marked (i : Fin 3) : A.group := ⟨A.t i,Subgroup.subset_closure ⟨i,rfl⟩⟩

theorem trivial (x : G) (h : x = 1 ∨ x = A.z) : A.π x = 1 := by
  rcases h with rfl|rfl
  · exact map_one _
  · exact A.sign

theorem product_one : A.t 0 * A.t 1 * A.t 2 = 1 := by
  simpa only [map_mul] using A.trivial _ A.product

theorem product_marked : A.marked 0 * A.marked 1 * A.marked 2 = 1 :=
  Subtype.ext A.product_one

theorem generate : Subgroup.closure (Set.range A.marked) = ⊤ := by
  let L := Subgroup.closure (Set.range A.marked)
  have he : A.group ≤ L.map A.group.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨A.marked i,Subgroup.subset_closure ⟨i,rfl⟩,rfl⟩
  apply top_unique
  intro g _
  obtain ⟨h,hh,eq⟩ := he g.property
  exact (show h = g from Subtype.ext eq) ▸ hh

def action : Action A.group where
  n := A.n
  pos := A.pos
  act := A.group.subtype
  trans x y := by
    apply A.connected {z | ∃ g : A.group, g.val x = z} ⟨x,1,rfl⟩ _ y
    rintro i _ ⟨g,rfl⟩
    exact ⟨A.marked i * g,rfl⟩

def genus := TheoremB.genus A.action A.marked

theorem hurwitz : 2 * (A.genus : ℝ) - 2 = (A.n : ℝ) - ∑ i, cycleCount (A.t i) :=
  TheoremB.hurwitz A.action A.marked A.product_marked A.generate

def cover : Cover where
  n := A.n
  g := A.genus
  pos := A.pos
  s := A.s
  lower := A.lower
  hyp := A.hyp
  t := A.t
  power i := by rw [t,← map_pow]; exact A.trivial _ (A.power i)
  rh := A.hurwitz

def arithmetic : Arithmetic A.cover G J where
  toFamily := A.toFamily
  π := A.π
  gen := A.gen
  sign := A.sign
  mark _ := rfl
  retained := A.retained
  prod := A.product_one
  transitive := A.connected

variable [Fintype J]

theorem dichotomy :
    (∀ i, orderOf (A.t i) = A.s i) ∨ (Small A.t ∧ A.n ≤ 4) :=
  A.arithmetic.dichotomy

theorem signature {G' J' : Type} [Group G'] [Fintype J'] (A' : Triple G' J')
    (outside : ¬Small A.t) (e : Fin A.n ≃ Fin A'.n)
    (same : ∀ i x, e (A.t i x) = A'.t i (e x)) : A.s = A'.s :=
  A.arithmetic.signature A'.arithmetic outside e same

theorem model (data : A.arithmetic.LocalData) : Moving.Model A.arithmetic.cutoff A.cover :=
  A.arithmetic.moving_model (A.arithmetic.localTests (A.arithmetic.splitTests data))

theorem large_period (data : A.arithmetic.LocalData)
    (i : Fin 3) (hi : 50 ≤ A.s i) (h : ¬Small A.t) :
    0 ≤ A.cover.defect - A.cover.ratio ∧
      A.cover.defect - A.cover.ratio ≤ 7 / ((A.s i : ℝ) - 1) :=
  (A.model data).large_period i hi h

theorem large_degree (tests : A.arithmetic.LocalData)
    (i : Fin 3) (hi : 50 ≤ A.s i) (h : ¬Small A.t) :
    2 ≤ A.genus ∧ A.n ≤ 45 * (A.genus-1) :=
  (A.model tests).large_degree i hi h

end Triple

variable {I : Type*} {G J : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (J i)]
    (A : ∀ i, Triple (G i) (J i))
    (tests : ∀ i, (A i).arithmetic.LocalData)
    (fixed : FixedPlace.Presentations (fun i => (A i).arithmetic.cutoff) (fun i => (A i).cover))
include tests fixed

theorem asymptotic (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i, N ≤ (A i).n →
      |(1 - ∑ j, 1 / ((A i).s j : ℝ)) - (2 * ((A i).genus : ℝ) - 2) / (A i).n| < ε :=
  Moving.asymptotic (fun i => (A i).model (tests i)) fixed ε he

theorem degree_bound :
    ∃ N : ℕ, ∀ i, (A i).n ≤ max N (168 * (A i).genus) :=
  Retained.degree_bound (Moving.inputs (fun i => (A i).model (tests i)) fixed)

theorem finite_markings (b : ℕ) :
    Set.Finite {x : Labelled | ∃ i, (A i).genus ≤ b ∧ (⟨(A i).n,(A i).t⟩ : Labelled) = x} :=
  Moving.finite_markings (fun i => (A i).model (tests i)) fixed b

end
end TriangularFiniteness.TheoremA

import Schedules.MotionAxes
import Schedules.Upper

/-!
# A fixed chart for the three motions

On the longitudinal axis use the right part of S and the left part of T.
Transversely refine by the scaled copies of S and T. A missing index gives
the terminal interval of a scaled copy. The supplying chart always has scale
one on the side where its label is needed.

An explicit description of the surviving boxes proves independence of
representatives. All continuity arguments take place on fixed chart pairs.
-/

noncomputable section
namespace Schedules.Upper.Motion
open Set
open scoped Classical

variable {n : ℕ} {S T : Shape n Bool} (k : Fin n) (a b t : unitInterval)

def piece (i : Fin n) (p q : Option Segment) : Segment :=
  if i = k then splice t p q else cross (mask a p) (mask b q)

def mark (S : Shape n Bool) (x : ∀ i, Option (S.I i)) : Bool :=
  if h : ∀ i, (x i).isSome then S.label fun i => (x i).get (h i) else false

def shape (S T : Shape n Bool) : Shape n Bool where
  I i := Option (S.I i) × Option (T.I i)
  finite _ := inferInstance
  label j :=
    if (j k).1.isSome then mark S fun i => (j i).1 else mark T fun i => (j i).2

def chart (R : Chart S) (W : Chart T) : Chart (shape k S T) :=
  ⟨fun i j => piece k a b t i (j.1.map (R.val i)) (j.2.map (W.val i)), by
    intro i
    by_cases h : i = k
    · simp only [piece, if_pos h]
      exact splice_axis (R.property i) (W.property i) t
    · simp only [piece, if_neg h]
      exact cross_axis (mask_axis (R.property i) a) (mask_axis (W.property i) b)⟩

theorem continuous_chart {X : Type} [TopologicalSpace X]
    {a b t : X → unitInterval} {R : X → Chart S} {W : X → Chart T}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t)
    (hR : Continuous R) (hW : Continuous W) :
    Continuous (fun x => chart k (a x) (b x) (t x) (R x) (W x)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have hr (u : S.I i) : Continuous fun x => (R x).val i u :=
    (continuous_apply u).comp ((continuous_apply i).comp hR.subtype_val)
  have hw (v : T.I i) : Continuous fun x => (W x).val i v :=
    (continuous_apply v).comp ((continuous_apply i).comp hW.subtype_val)
  change Continuous fun x => piece k (a x) (b x) (t x) i
    (j.1.map ((R x).val i)) (j.2.map ((W x).val i))
  rcases j with ⟨_|u,_|v⟩ <;> by_cases hi : i = k <;>
    simp only [piece, hi, if_pos, if_false, Option.map, splice, mask, cross] <;> fun_prop

abbrev Flags (n : ℕ) := Fin n → Bool

def select {E : Fin n → Type} (m : Flags n) (j : ∀ i, E i) (i : Fin n) : Option (E i) :=
  if m i then some (j i) else none

def packet (m : Flags n) (x : Schedules.Box n) (c : Bool) :=
  (select (E := fun _ => Segment) m x, if ∀ i, m i then c else false)

def combine (P Q : (Fin n → Option Segment) × Bool) : Schedules.Box n × Bool :=
  (fun i => piece k a b t i (P.1 i) (Q.1 i), if (P.1 k).isSome then P.2 else Q.2)

private theorem mark_select (m : Flags n) (j : ∀ i, S.I i) :
    mark S (select m j) = if ∀ i, m i then S.label j else false := by
  have he (i) : (select m j i).isSome = m i := by
    cases h : m i <;> simp [select,h]
  unfold mark
  split_ifs with h h' h'
  · congr 1
    funext i
    simp [select,h' i]
  · exact (h' (fun i => (he i).symm.trans (h i))).elim
  · exact (h (fun i => (he i).trans (h' i))).elim
  · rfl

private theorem opts (m : Flags n) (R : Chart S) (j : ∀ i, S.I i) (i : Fin n) :
    (select m j i).map (R.val i) =
      select (E := fun _ => Segment) m (box ⟨S,R⟩ j) i := by
  cases h : m i <;> simp [select,h,box]

private theorem slots_eq (R : Chart S) (W : Chart T) (m l : Flags n)
    (j : ∀ i, S.I i) (h : ∀ i, T.I i) :
    let z := fun i => (select m j i,select l h i)
    (box ⟨shape k S T,chart k a b t R W⟩ z, (shape k S T).label z) =
      combine k a b t (packet m (box ⟨S,R⟩ j) (S.label j))
        (packet l (box ⟨T,W⟩ h) (T.label h)) := by
  apply Prod.ext
  · funext i
    exact congrArg₂ (piece k a b t i) (opts m R j i) (opts l W h i)
  · change (if (select m j k).isSome then mark S (select m j) else mark T (select l h)) = _
    rw [mark_select, mark_select]
    cases he : m k <;> simp [combine, packet, select, he]

private theorem sources {i : Fin n} {p q : Option Segment}
    (h : (piece k a b t i p q).1 < (piece k a b t i p q).2) :
    (∀ u, p = some u → u.1 < u.2) ∧ (∀ v, q = some v → v.1 < v.2) := by
  by_cases hi : i = k
  · rw [piece, if_pos hi] at h
    cases p <;> cases q <;> simp [splice] at h ⊢
    · exact h.2.elim (fun h' => h.1.trans h') id
    · exact h.2
  · rw [piece, if_neg hi] at h
    have H := cross_pos h
    constructor
    · rintro u rfl
      exact lt_of_mul_lt_mul_left
        (((le_max_left ..).trans_lt H).trans_le (min_le_left ..)) a.property.1
    · rintro v rfl
      exact lt_of_mul_lt_mul_left
        (((le_max_right ..).trans_lt H).trans_le (min_le_right ..)) b.property.1

private theorem completion (R : Chart S) (z : ∀ i, Option (S.I i))
    (hz : ∀ i, ∀ u, (z i).map (R.val i) = some u → u.1 < u.2) :
    ∃ (m : Flags n) (j : ∀ i, S.I i), select m j = z ∧ Schedules.Positive (box ⟨S,R⟩ j) := by
  have H (i : Fin n) : ∃ (b : Bool) (j : S.I i), (if b then some j else none) = z i ∧
      (R.val i j).1 < (R.val i j).2 := by
    cases e : z i with
    | none =>
      obtain ⟨j,hj,_⟩ := (R.property i).2.2 0
      exact ⟨false,j,rfl,hj⟩
    | some j => exact ⟨true,j,rfl,hz i _ (by rw [e]; rfl)⟩
  choose m j hm hj using H
  exact ⟨m,j,funext hm,hj⟩

def result (u v : Binary n) : Set (Schedules.Box n × Bool) :=
  {z | Schedules.Positive z.1 ∧ ∃ x c y d m l, (x,c) ∈ parts u ∧ (y,d) ∈ parts v ∧
    combine k a b t (packet m x c) (packet l y d) = z}

theorem chart_parts (R : Chart S) (W : Chart T) :
    boxes ⟨shape k S T,chart k a b t R W⟩ = result k a b t (q ⟨S,R⟩) (q ⟨T,W⟩) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hs (i : Fin n) := sources k a b t (i := i)
      (p := (w i).1.map (R.val i)) (q := (w i).2.map (W.val i)) (hw i)
    obtain ⟨m,j,hj,hpos⟩ := completion R (fun i => (w i).1) (fun i => (hs i).1)
    obtain ⟨l,h,hh,hpos'⟩ := completion W (fun i => (w i).2) (fun i => (hs i).2)
    refine ⟨hw, _, _, _, _, m, l, ⟨j,hpos,rfl⟩, ⟨h,hpos',rfl⟩, ?_⟩
    rw [← slots_eq k a b t R W m l j h]
    simp only [hj,hh]
    rfl
  · rintro ⟨hp,x,c,y,d,m,l,⟨j,_,he⟩,⟨h,_,hf⟩,hz⟩
    cases he
    cases hf
    have e := (slots_eq k a b t R W m l j h).trans hz
    refine ⟨_,?_,e⟩
    exact Eq.mpr (congrArg Schedules.Positive (congrArg Prod.fst e)) hp

/-- The representative is arbitrary. The positive boxes are intrinsic. -/
def mix (u v : Binary n) : Binary n :=
  q ⟨shape k u.out.1 v.out.1, chart k a b t u.out.2 v.out.2⟩

theorem parts_mix (u v : Binary n) : parts (mix k a b t u v) = result k a b t u v := by
  have hu : q u.out = u := Quotient.out_eq u
  have hv : q v.out = v := Quotient.out_eq v
  exact (chart_parts k a b t u.out.2 v.out.2).trans
    (congrArg₂ (result k a b t) hu hv)

theorem ext {u v : Binary n} (h : parts u = parts v) : u = v := by
  induction u using Quotient.inductionOn
  induction v using Quotient.inductionOn
  exact Quotient.sound h

theorem chart_mix (R : Chart S) (W : Chart T) :
    q ⟨shape k S T, chart k a b t R W⟩ = mix k a b t (q ⟨S,R⟩) (q ⟨T,W⟩) := by
  apply ext
  rw [parts_mix]
  exact chart_parts k a b t R W

end Schedules.Upper.Motion

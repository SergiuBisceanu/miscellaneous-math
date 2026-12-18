import Schedules.MotionChart

/-!
# Surviving labels and the ends of the motions

One longitudinal slot determines the source label. On each transverse axis
a positive intersection with the full scale copy retains a genuine source
interval. At scale zero the other copy contributes just [0,1].
-/

noncomputable section
namespace Schedules.Upper.Motion
open Set
open scoped Classical

variable {n : ℕ} {u v : Binary n} {a b t : unitInterval} {z : Schedules.Box n} {s : Bool}

private theorem bounds (h : (z,s) ∈ parts u) (i : Fin n) :
    0 ≤ (z i).1 ∧ (z i).1 < (z i).2 ∧ (z i).2 ≤ 1 := by
  induction u using Quotient.inductionOn with
  | _ r =>
    obtain ⟨j,hj,h⟩ := h
    cases h
    exact ⟨(chart_bounds r j i).1.1,hj i,(chart_bounds r j i).2.2⟩

private theorem nonempty (u : Binary n) : ∃ z s, (z,s) ∈ parts u := by
  induction u using Quotient.inductionOn with
  | _ r =>
    choose j hj using fun i => (r.2.property i).2.2 0
    exact ⟨_,_,j,fun i => (hj i).1,rfl⟩

private theorem comm (x y : Segment) : cross x y = cross y x := by
  unfold cross
  rw [max_comm x.1 y.1, min_comm x.2 y.2]

private theorem transverse {x w : Segment} {m : Bool} {y : Option Segment}
    (hx : 0 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ 1)
    (he : cross (mask 1 (if m then some x else none)) (mask b y) = w)
    (hp : w.1 < w.2) :
    m = true ∧ x.1 ≤ w.1 ∧ w.2 ≤ x.2 ∧ (b = 0 → w = x) := by
  subst w
  have H := cross_pos hp
  cases m with
  | false =>
    have h := ((le_max_left ..).trans_lt H).trans_le (min_le_left ..)
    exact (lt_irrefl _ h).elim
  | true =>
    have h1 : mask 1 (if true then some x else none) = x := by simp [mask]
    rw [h1] at H ⊢
    refine ⟨rfl,le_max_left ..,max_le (H.le.trans (min_le_left ..)) (min_le_left ..),?_⟩
    rintro rfl
    cases y with
    | none =>
      change cross x (0,1) = x
      simp only [cross,max_eq_left hx.1,min_eq_left hx.2.2,max_eq_right hx.2.1.le,Prod.mk.eta]
    | some p =>
      have h := ((le_max_right ..).trans_lt H).trans_le (min_le_right ..)
      simp [mask] at h

def Aligned (k : Fin n) (b : unitInterval) (x z : Schedules.Box n) : Prop :=
  ∀ i, i ≠ k → (x i).1 ≤ (z i).1 ∧ (z i).2 ≤ (x i).2 ∧ (b = 0 → z i = x i)

theorem origin (k : Fin n) (ha : a = 1 ∨ t = 1) (hb : b = 1 ∨ t = 0)
    (h : (z,s) ∈ parts (mix k a b t u v)) :
    ((t : ℝ) < 1 ∧ ∃ x, (x,s) ∈ parts u ∧ Aligned k b x z ∧
       z k = (max (x k).1 (t : ℝ), (x k).2)) ∨
    (0 < (t : ℝ) ∧ ∃ y, (y,s) ∈ parts v ∧ Aligned k a y z ∧
       z k = ((y k).1, min (y k).2 (t : ℝ))) := by
  rw [parts_mix] at h
  obtain ⟨hp,x,c,y,d,m,l,hx,hy,he⟩ := h
  have E (i : Fin n) :
      piece k a b t i (if m i then some (x i) else none) (if l i then some (y i) else none) =
        z i := congrFun (Prod.mk.inj he).1 i
  have H : (if m k then (if ∀ i, m i then c else false) else
      (if ∀ i, l i then d else false)) = s := by
    have hh := (Prod.mk.inj he).2
    cases hmk : m k <;> simpa [packet,select,hmk] using hh
  have ek := E k
  rw [piece, if_pos rfl] at ek
  have hk : (z k).1 < (z k).2 := hp k
  rw [← ek] at hk
  cases hm : m k <;> cases hl : l k <;>
    simp only [hm, hl, Bool.false_eq_true, if_false, if_true, splice] at ek hk H
  · exact (lt_irrefl _ hk).elim
  · have hh : (y k).1 < (t : ℝ) :=
      lt_of_not_ge fun hn => hk.not_ge (le_min (min_le_left ..) ((min_le_left ..).trans hn))
    have ht := (bounds hy k).1.trans_lt hh
    have hb' : b = 1 := hb.resolve_right (fun ht' => ht.ne' (by rw [ht']; rfl))
    subst b
    have hs (i : Fin n) (hi : i ≠ k) : l i = true ∧ (y i).1 ≤ (z i).1 ∧
        (z i).2 ≤ (y i).2 ∧ (a = 0 → z i = y i) := by
      have ei := E i
      rw [piece, if_neg hi, comm] at ei
      exact transverse (bounds hy i) ei (hp i)
    have hall (i : Fin n) : l i = true := by
      by_cases hi : i = k
      · exact hi.symm ▸ hl
      · exact (hs i hi).1
    rw [if_pos hall] at H
    exact .inr ⟨ht,y,H ▸ hy,fun i hi => (hs i hi).2,by
      rw [← ek,min_eq_right hh.le,min_comm]⟩
  · have hh : (t : ℝ) < (x k).2 :=
      lt_of_not_ge fun hn => hk.not_ge (max_le (le_max_left ..) (hn.trans (le_max_left ..)))
    have ht := hh.trans_le (bounds hx k).2.2
    have ha' : a = 1 := ha.resolve_right (fun ht' => ht.ne (by rw [ht']; rfl))
    subst a
    have hs (i : Fin n) (hi : i ≠ k) : m i = true ∧ (x i).1 ≤ (z i).1 ∧
        (z i).2 ≤ (x i).2 ∧ (b = 0 → z i = x i) := by
      have ei := E i
      rw [piece, if_neg hi] at ei
      exact transverse (bounds hx i) ei (hp i)
    have hall (i : Fin n) : m i = true := by
      by_cases hi : i = k
      · exact hi.symm ▸ hm
      · exact (hs i hi).1
    rw [if_pos hall] at H
    exact .inl ⟨ht,x,H ▸ hx,fun i hi => (hs i hi).2,by
      rw [← ek,max_eq_right hh.le,max_comm]⟩
  · exact (lt_irrefl _ hk).elim

def Restriction (z : Schedules.Box n) (s : Bool) (u : Binary n) (b : unitInterval) : Prop :=
  ∃ x, (x,s) ∈ parts u ∧ ∀ i,
    (x i).1 ≤ (z i).1 ∧ (z i).2 ≤ (x i).2 ∧ (b = 0 → z i = x i)

theorem start_source (k : Fin n) (h : (z,s) ∈ parts (mix k 1 b 0 u v)) :
    Restriction z s u b := by
  obtain ⟨_,x,hx,ht,hk⟩ :=
    (origin k (.inl rfl) (.inr rfl) h).resolve_right (fun h => lt_irrefl _ h.1)
  refine ⟨x,hx,fun i => ?_⟩
  by_cases hi : i = k
  · subst i
    have e : z k = x k := by
      rw [hk,max_eq_left (show ((0 : unitInterval) : ℝ) ≤ _ from (bounds hx k).1)]
    rw [e]
    exact ⟨le_rfl,le_rfl,fun _ => rfl⟩
  · exact ht i hi

theorem finish_source (k : Fin n) (h : (z,s) ∈ parts (mix k a 1 1 u v)) :
    Restriction z s v a := by
  obtain ⟨_,y,hy,ht,hk⟩ :=
    (origin k (.inr rfl) (.inl rfl) h).resolve_left (fun h => lt_irrefl _ h.1)
  refine ⟨y,hy,fun i => ?_⟩
  by_cases hi : i = k
  · subst i
    have e : z k = y k := by
      rw [hk,min_eq_left (show _ ≤ ((1 : unitInterval) : ℝ) from (bounds hy k).2.2)]
    rw [e]
    exact ⟨le_rfl,le_rfl,fun _ => rfl⟩
  · exact ht i hi

theorem Restriction.refines (h : Restriction z s u b) :
    ∃ x, (x,s) ∈ parts u ∧ ∀ i, (x i).1 ≤ (z i).1 ∧ (z i).2 ≤ (x i).2 := by
  obtain ⟨x,hx,ht⟩ := h
  exact ⟨x,hx,fun i => ⟨(ht i).1,(ht i).2.1⟩⟩

theorem Restriction.mem (h : Restriction z s u 0) : (z,s) ∈ parts u := by
  obtain ⟨x,hx,ht⟩ := h
  have he : z = x := funext fun i => (ht i).2.2 rfl
  exact he.symm ▸ hx

theorem middle_source (k : Fin n) (t : unitInterval) (u v : Binary n) :
    Clipped k t (mix k 1 1 t u v) u v := by
  intro z s h
  rcases origin k (.inl rfl) (.inl rfl) h with ⟨_,x,hx,ht,hk⟩ | ⟨_,y,hy,ht,hk⟩
  · exact ⟨x,fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩,.inr ⟨hx,hk⟩⟩
  · exact ⟨y,fun i hi => ⟨(ht i hi).1,(ht i hi).2.1⟩,.inl ⟨hy,hk⟩⟩

private theorem id_piece (k i : Fin n) (h : (z,s) ∈ parts u) :
    piece k 1 0 0 i (some (z i)) none = z i ∧
    piece k 0 1 1 i none (some (z i)) = z i := by
  obtain ⟨hl,hm,hr⟩ := bounds h i
  have hl' := hl.trans hm.le
  have hr' := hm.le.trans hr
  have H : mask 1 (some (z i)) = z i := by simp [mask]
  by_cases hi : i = k
  · rw [piece, piece, if_pos hi, if_pos hi]
    change (max 0 (z i).1, max 0 (z i).2) = z i ∧
      (min 1 (z i).1, min 1 (z i).2) = z i
    rw [max_eq_right hl,max_eq_right hl',min_eq_right hr',min_eq_right hr]
    exact ⟨rfl,rfl⟩
  · rw [piece, piece, if_neg hi, if_neg hi, H, comm (mask 0 none)]
    change cross (z i) (0,1) = z i ∧ cross (z i) (0,1) = z i
    simp [cross,max_eq_left hl,min_eq_left hr,max_eq_right hm.le]

theorem at_start (k : Fin n) (u v : Binary n) : mix k 1 0 0 u v = u := by
  apply ext
  apply Subset.antisymm
  · rintro ⟨z,s⟩ h
    exact (start_source k h).mem
  · rintro ⟨z,s⟩ h
    obtain ⟨y,d,hy⟩ := nonempty v
    rw [parts_mix]
    refine ⟨fun i => (bounds h i).2.1,z,s,y,d,fun _ => true,fun _ => false,h,hy,?_⟩
    apply Prod.ext
    · exact funext fun i => (id_piece k i h).1
    · simp [combine, packet, select]

theorem at_finish (k : Fin n) (u v : Binary n) : mix k 0 1 1 u v = v := by
  apply ext
  apply Subset.antisymm
  · rintro ⟨z,s⟩ h
    exact (finish_source k h).mem
  · rintro ⟨z,s⟩ h
    obtain ⟨x,c,hx⟩ := nonempty u
    rw [parts_mix]
    refine ⟨fun i => (bounds h i).2.1,x,c,z,s,fun _ => false,fun _ => true,hx,h,?_⟩
    apply Prod.ext
    · exact funext fun i => (id_piece k i h).2
    · simp [combine, packet, select]

end Schedules.Upper.Motion

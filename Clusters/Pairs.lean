import Clusters.Results

namespace Clusters

/-- Print the center first, followed by the two attachments on each edge. -/
def positions (w : Witness) : List ℕ :=
  (List.finRange 5).map (fun i => w.idx i + 1)

def exchanged (x y : Witness) : Bool :=
  x.idx 0 == y.idx 0 && x.idx 1 == y.idx 3 && x.idx 2 == y.idx 4 &&
    x.idx 3 == y.idx 1 && x.idx 4 == y.idx 2 && decide (positions x).Nodup

noncomputable def pairCenters : List Witness → Option (List ℕ)
  | [] => some []
  | [_] => none
  | x :: y :: ws =>
    if exchanged x y then (pairCenters ws).map (fun cs => (x.idx 0 + 1) :: cs)
    else none

/-- An independent description of the two witnesses associated to each
central index. The number in the paper is one-based. -/
theorem center_sound {ws : List Witness} {cs : List ℕ}
    (h : pairCenters ws = some cs) {n : ℕ} (hn : n ∈ cs) :
    ∃ x ∈ ws, ∃ y ∈ ws, x.idx 0 + 1 = n ∧
      (positions x).Nodup ∧ (positions y) =
        [n, x.idx 3 + 1, x.idx 4 + 1, x.idx 1 + 1, x.idx 2 + 1] ∧ x ≠ y := by
  induction ws using pairCenters.induct generalizing cs with
  | case1 => simp [pairCenters] at h; subst cs; simp at hn
  | case2 => simp [pairCenters] at h
  | case3 x y ws he ih =>
      rw [pairCenters, if_pos he] at h
      cases hc : pairCenters ws with
      | none => simp [hc] at h
      | some rest =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        subst cs
        rcases List.mem_cons.mp hn with rfl | hn
        · simp only [exchanged, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
          obtain ⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,hd⟩ := he
          refine ⟨x, by simp, y, by simp, rfl, hd, ?_, ?_⟩
          · rw [show positions y = [y.idx 0 + 1, y.idx 1 + 1, y.idx 2 + 1,
                y.idx 3 + 1, y.idx 4 + 1] from rfl, ← e0, ← e1, ← e2, ← e3, ← e4]
          · intro hxy
            subst y
            change [x.idx 0+1, x.idx 1+1, x.idx 2+1, x.idx 3+1, x.idx 4+1].Nodup at hd
            exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [e1])
        · obtain ⟨a, ha, b, hb, H⟩ := ih hc hn
          exact ⟨a, by simp [ha], b, by simp [hb], H⟩
  | case4 x y ws he => simp [pairCenters, he] at h

def centers : List ℕ := [1,2,3,4,9,11,13,18,19,20,26,29,37,40,41,48,52,85]

theorem paired :
    (∀ w ∈ examples, Valid library w) ∧ examples.Pairwise (fun x y => ¬ Similar x y) ∧
    ∀ n ∈ centers, ∃ x ∈ examples, ∃ y ∈ examples, x.idx 0 + 1 = n ∧
      (positions x).Nodup ∧ (positions y) =
        [n, x.idx 3 + 1, x.idx 4 + 1, x.idx 1 + 1, x.idx 2 + 1] ∧ x ≠ y := by
  have hc : pairCenters examples =
      some [1,3,9,4,13,40,18,48,37,41,2,29,52,11,19,85,20,26] := by decide +kernel
  have hm : centers.all (fun n =>
      [1,3,9,4,13,40,18,48,37,41,2,29,52,11,19,85,20,26].contains n) = true := by
    decide +kernel
  refine ⟨witnesses.1, witnesses.2, fun n hn => center_sound hc ?_⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hm n hn)

end Clusters

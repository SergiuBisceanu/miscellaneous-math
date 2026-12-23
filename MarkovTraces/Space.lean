import MarkovTraces.Completion
import MarkovTraces.Components

/-! The coordinate correspondence preserves the topology of the solution set. -/
noncomputable section
namespace MarkovTraces

variable {ι : Type}

/-- Read off the nine blocks, with the usual real topology in each entry. -/
def Joint.fields (M : Joint ι) :=
  (M.D, (M.p, M.q), (M.xO, M.yO), (M.xx, M.xy), (M.yx, M.yy))

instance : TopologicalSpace (Joint ι) := TopologicalSpace.induced Joint.fields inferInstance

variable [Fintype ι] {d : Data ι}

def completions (d : Data ι) := {M : Joint ι | Completes d M}

omit [Fintype ι] in
private theorem continuous_candidate (ha : d.a < 1) :
    Continuous (fun z : region d => candidate d z.val.1 z.val.2) := by
  have den (z : region d) : 1 - z.val.1 * z.val.2 ≠ 0 :=
    (sub_pos.mpr (lt_of_le_of_lt z.property.2.2.2.2.1 ha)).ne'
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def, Joint.fields, candidate]
  unfold direct enterX enterY
  fun_prop (disch := exact den)

private theorem continuous_parameters (ha : d.a < 1) (hb : d.b < 1) :
    Continuous (fun N : completions d => (N.val.r, N.val.s)) := by
  have hi : Continuous (Joint.fields : Joint ι → _) := continuous_induced_dom
  have hi' := hi.comp (continuous_subtype_val (p := fun N => Completes d N))
  have hx (N : completions d) : 1 - N.val.xx ≠ 0 :=
    (sub_pos.mpr (completion_bounds ha hb N.property).1).ne'
  have hy (N : completions d) : 1 - N.val.yy ≠ 0 :=
    (sub_pos.mpr (completion_bounds ha hb N.property).2.1).ne'
  exact (hi'.snd.snd.snd.fst.snd.div
    (continuous_const.sub hi'.snd.snd.snd.fst.fst) hx).prodMk
    (hi'.snd.snd.snd.snd.fst.div (continuous_const.sub hi'.snd.snd.snd.snd.snd) hy)

/-- The switching probabilities give global continuous coordinates in both directions. -/
def completionHomeomorph (hd : Normalized d) (ha : d.a < 1) (hb : d.b < 1) :
    region d ≃ₜ completions d where
  toEquiv := coordinates hd ha hb
  continuous_toFun := (continuous_candidate ha).subtype_mk _
  continuous_invFun := (continuous_parameters ha hb).subtype_mk _

private theorem component_image_le {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (e : s ≃ₜ t) :
    (connectedComponentIn t '' t).encard ≤ (connectedComponentIn s '' s).encard := by
  let F : Set X → Set Y := fun A => (fun x : s => (e x).val) '' (Subtype.val ⁻¹' A)
  apply le_trans _ (Set.encard_image_le F _)
  apply Set.encard_mono
  rintro _ ⟨y, hy, rfl⟩
  let x := e.symm ⟨y, hy⟩
  refine ⟨connectedComponentIn s x.val, ⟨x.val, x.property, rfl⟩, ?_⟩
  have he : e '' connectedComponent x = connectedComponent (⟨y, hy⟩ : t) := by
    simpa [x, connectedComponentIn_univ, e.surjective.range_eq] using
      e.image_connectedComponentIn (Set.mem_univ x)
  unfold F
  rw [connectedComponentIn_eq_image x.property, connectedComponentIn_eq_image hy,
    Set.preimage_image_eq _ Subtype.val_injective, ← he, Set.image_image]

theorem component_count_eq (hd : Normalized d) (ha : d.a < 1) (hb : d.b < 1) :
    (connectedComponentIn (completions d) '' completions d).encard =
      (connectedComponentIn (region d) '' region d).encard :=
  le_antisymm (component_image_le (completionHomeomorph hd ha hb))
    (component_image_le (completionHomeomorph hd ha hb).symm)

/-- A bound for the space of joint stochastic matrices with both prescribed traces. -/
theorem completion_component_bound [Nonempty ι] (hd : Normalized d) (ha : d.a < 1) (hb : d.b < 1)
    (hu : ∀ i, 0 ≤ d.u i) (hv : ∀ i, 0 ≤ d.v i) (hc : ∀ i, 0 ≤ d.c i) (hf : ∀ i, 0 ≤ d.f i) :
    (connectedComponentIn (completions d) '' completions d).encard ≤
      ((Fintype.card ι ^ 2 + 1 : ℕ) : ℕ∞) := by
  rw [component_count_eq hd ha hb]
  exact component_bound (rectangle_of_ratios hu hv hc hf) rfl ((min_le_left _ _).trans_lt ha) hc hv

end MarkovTraces

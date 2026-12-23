import GridTower.Geometry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separating binary vectors by transvections

A vector outside the span of two others can be moved by a transvection
fixing both. This also supplies transitivity on nonzero vectors.
-/

namespace GridTower.Geometry

variable {q : ℕ}

theorem twiceV (x : V q) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

theorem separation_form {x y z : V q}
    (hz : z ≠ 0) (hzx : z ≠ x) (hzy : z ≠ y) (hzxy : z ≠ y + x) :
    ∃ f : Module.Dual (ZMod 2) (V q), f x = 0 ∧ f y = 0 ∧ f z = 1 := by
  let L := Submodule.span (ZMod 2) ({y, x} : Set (V q))
  have hz' : z ∉ L := by
    intro he
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp he
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
    · exact hz (by simpa using hab.symm)
    · exact hzx (by simpa using hab.symm)
    · exact hzy (by simpa using hab.symm)
    · exact hzxy (by simpa using hab.symm)
  obtain ⟨f, hf, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz' inferInstance
  have vanish (v : V q) (hv : v ∈ L) : f v = 0 := by
    have hm : f v ∈ L.map f := Submodule.mem_map_of_mem hv
    rwa [he, Submodule.mem_bot] at hm
  exact ⟨f, vanish x (Submodule.subset_span (by simp)), vanish y (Submodule.subset_span (by simp)),
    (bit_cases _).resolve_left hf⟩

def shearAt (x : V q) (f : Module.Dual (ZMod 2) (V q)) (h : f x = 0) : G q :=
  let t (v : V q) := v + f v • x
  have ht : Function.Involutive t := by
    intro v
    simp only [t, map_add, map_smul, h, smul_zero, add_zero, add_assoc, twiceV]
  ⟨⟨t, t, ht, ht⟩, fun v w => by
    change v + w + f (v + w) • x = (v + f v • x) + (w + f w • x)
    rw [map_add, add_smul, add_add_add_comm]⟩

theorem separate {x y z : V q} (hx : x ≠ 0) (hz : z ≠ 0)
    (hzx : z ≠ x) (hzy : z ≠ y) (hzxy : z ≠ y + x) :
    ∃ a : G q, Point x a ∧ a y = y ∧ a z = z + x := by
  obtain ⟨f, hx', hy', hz'⟩ := separation_form hz hzx hzy hzxy
  let a := shearAt x f hx'
  have act (v : V q) : a v = v + f v • x := rfl
  have he : a z = z + x := by rw [act, hz', one_smul]
  refine ⟨a, ⟨hx, ?_, ?_⟩, by rw [act, hy', zero_smul, add_zero], he⟩
  · intro h
    rw [h, AddAut.one_apply] at he
    exact hx (left_eq_add.mp he)
  · intro v
    rcases bit_cases (f v) with e | e
    · exact .inl (by rw [act, e, zero_smul, add_zero])
    · exact .inr (by rw [act, e, one_smul])

theorem move_at {x y : V q} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ x) :
    ∃ a : G q, Point x a ∧ a y = y + x := by
  obtain ⟨a, ha, _, he⟩ := separate (y := 0) hx hy hyx hy (by simpa using hyx)
  exact ⟨a, ha, he⟩

theorem sum_ne_zero {x y : V q} (h : x ≠ y) : x + y ≠ 0 :=
  fun e => h (add_right_cancel (e.trans (twiceV y).symm))

theorem point_transitive {x y : V q} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ a : G q, a x = y := by
  by_cases h : x = y
  · exact ⟨1, h⟩
  obtain ⟨a, _, he⟩ := move_at (sum_ne_zero h) hx (fun e => hy (left_eq_add.mp e))
  exact ⟨a, by rw [he, ← add_assoc, twiceV, zero_add]⟩

end GridTower.Geometry

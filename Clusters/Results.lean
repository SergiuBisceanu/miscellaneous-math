import Clusters.Data
import Clusters.Library

namespace Clusters

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The arithmetic tests on each supplied row, followed by the ranking.
This statement makes no assumption about the completeness of the search. -/
theorem scored :
    inputs.length = 90 ∧ (∀ row ∈ inputs, checkRow row = true) ∧
    rankShapes inputs = library := by
  refine ⟨by decide +kernel, checkRows_iff.mp ?_, ?_⟩
  · decide +kernel
  · decide +kernel

theorem primitive : ∀ t ∈ library, PrimitiveHeronian t :=
  checkLibrary_sound (areas := areas) (by decide +kernel)

/-- An ordered list supports k different extensions when it consists of
distinct primitive Heronian shapes and we have k pairwise nonsimilar
lattice witnesses with the required five ordered lookups. -/
def Supports (ts : List Shape) (k : ℕ) : Prop :=
  ts.Nodup ∧ (∀ t ∈ ts, PrimitiveHeronian t) ∧
    ∃ ws : List Witness, ws.length = k ∧ (∀ w ∈ ws, Valid ts w) ∧
      ws.Pairwise (fun x y => ¬ Similar x y)

theorem witnesses :
    (∀ w ∈ examples, Valid library w) ∧ examples.Pairwise (fun x y => ¬ Similar x y) :=
  checkAll_sound (by decide +kernel)

theorem full_list : library.length = 407 ∧ Supports library 36 := by
  exact ⟨by decide +kernel, by decide +kernel, primitive, examples, by decide +kernel, witnesses⟩

theorem bounded_list : shortList.length = 252 ∧ Supports shortList 14 := by
  refine ⟨by decide +kernel, full_list.2.1.filter _, ?_, shortExamples, by decide +kernel,
    checkAll_sound ?_⟩
  · intro t ht
    exact primitive t (List.mem_filter.mp ht).1
  · decide +kernel

/-- Both bounds apply to the list computed from the arithmetic inputs. -/
theorem triangle_selection :
    let ts := rankShapes inputs
    let small := ts.filter fun t => t.2.2 ≤ 6000000
    ts.length = 407 ∧ Supports ts 36 ∧ small.length = 252 ∧ Supports small 14 := by
  rw [scored.2.2]
  exact ⟨full_list.1, full_list.2, bounded_list⟩

end Clusters

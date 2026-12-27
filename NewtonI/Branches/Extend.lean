import NewtonI.Selection.Binary

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Branches
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 Physical Physical.Trial Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {n : ℕ} {i j k x y : Fin n} {σ τ : Finset (Arm n)} {a b : Arm n}

open Pair Particles
abbrev Leaves (i j : Fin n) (m : ℕ) := ↥((others i j).powersetCard m)
variable {m : ℕ} (ne : i ≠ j) (J : Leaves i j m)

lemma split_leaves : i ∉ J.val ∧ j ∉ J.val ∧ J.val.card = m := by
  obtain ⟨le,card⟩ := Finset.mem_powersetCard.mp J.2
  exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (le h)).2).1 rfl,
    fun h => (Finset.mem_erase.mp (le h)).1 rfl,card⟩

include ne
lemma away : i ∉ insert j J.val := by
  simp [ne,(split_leaves J).1]

abbrev extendBy (ne : i ≠ j) (J : Leaves i j m) := star (away ne J)

lemma has_edge : dimer (Edge.make ne) ≤ extendBy ne J := by
  rw [dimer_mem,key_make,extendBy,star_mem]
  exact .inl ⟨rfl,Finset.mem_insert_self ..⟩

lemma extend_size : (extendBy ne J).edgeSet.ncard = m+1 := by
  rw [extendBy,star_size,Finset.card_insert_of_notMem (split_leaves J).2.1,(split_leaves J).2.2]

lemma extend_injective : Injective (extendBy (m:=m) ne) := by
  intro X Y h
  have hv := congrArg SimpleGraph.Subgraph.verts h
  rw [extendBy,extendBy,star_verts,star_verts] at hv
  have eq := Finset.coe_injective hv
  apply Subtype.ext
  have hi := (split_leaves X).1
  have hj := (split_leaves X).2.1
  have hi' := (split_leaves Y).1
  have hj' := (split_leaves Y).2.1
  ext x
  by_cases he : x = i
  · simp [he,hi,hi']
  by_cases hjx : x = j
  · simp [hjx,hj,hj']
  simpa [he,hjx] using Finset.ext_iff.mp eq x

end
end NewtonI.Branches

import CoulombR3.Section3.SeedInside
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


open Reduction Reduction.Blocks
attribute [local instance high] Coordinates.Replay.liveEq
variable {F : SimpleGraph V} {a b : ℕ → ℝ} {o : Option V} {i j : ℕ}
  {L : List (Sym2 V)} {S : Finset (Live G F)} {P : List (F.ConnectedComponent × Live G F)}

lemma internal_member {p : Option (Sym2 V)} (s : ScheduledInternal G F w a b i p L)
    (ask : ∀ e, p = some e → e ∈ G.edgeSet) : ∀ e ∈ L, e ∈ G.edgeSet := by
  cases p with
  | none =>
    simp only [ScheduledInternal] at s
    split at s
    · obtain ⟨x,m,rfl,_⟩ := s
      intro e v
      rw [List.mem_singleton.mp v]
      exact (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1
    exact fun _ m => (scheduled_mem s _ m).1
  | some e =>
    obtain ⟨M,rfl,u,_⟩ := s
    intro f t
    rcases List.mem_cons.mp t with rfl|m
    · exact ask _ rfl
    exact edgeSet_mono (deleteEdges_le _) (scheduled_mem u _ m).1

lemma core_inside {J : G.Subgraph} {F : SimpleGraph J.verts} {w : Sym2 J.verts → ℝ}
    {p : Option (Sym2 J.verts)} {Y : List (Sym2 J.verts)}
    (s : ScheduledInternal J.coe F w a b i p Y)
    (ask : ∀ e, p = some e → e ∈ J.coe.edgeSet) :
    ∀ e ∈ (Y.map (embedEdge J)).toFinset, e ∈ J.edgeSet := by
  intro e h
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have v := internal_member s ask _ m
  rw [Subgraph.edgeSet_coe] at v
  exact v

end
end CoulombR3.Section3.Specification

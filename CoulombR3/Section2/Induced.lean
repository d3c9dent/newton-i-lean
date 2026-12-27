import CoulombR3.Section2.WeightedGraph

/-!
# Induced subgraphs of stamped graphs

This file defines the subgraph of a stamped graph cut out by an underlying subgraph, and in
particular induced stamped subgraphs on a set of vertices.
-/

open scoped BigOperators
open scoped Classical
open Set

namespace CoulombR3
namespace Section2
namespace StampedSubgraph

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {G : SimpleGraph V}

/-- Restrict a stamped graph to an underlying subgraph, keeping the inherited stamps. -/
noncomputable def ofSubgraph (H : StampedSubgraph G S) (K : G.Subgraph) (hK : K ≤ H.sub) :
    StampedSubgraph G S where
  sub := K
  stamp := fun e => if e ∈ K.edgeSet then H.stamp e else none
  stamp_support := by
    intro e
    by_cases he : e ∈ K.edgeSet
    · have heH : e ∈ H.sub.edgeSet := SimpleGraph.Subgraph.edgeSet_mono hK he
      simp [he, (H.stamp_support e).mpr heH]
    · simp [he]

/-- The stamped subgraph induced on a set of vertices contained in the original vertex set. -/
noncomputable def induce (H : StampedSubgraph G S) (U : Set V) (hU : U ⊆ H.sub.verts) :
    StampedSubgraph G S :=
  H.ofSubgraph (H.sub.induce U) (by
    refine ⟨?_, ?_⟩
    · exact hU
    · intro u v huv
      exact (SimpleGraph.Subgraph.induce_adj H.sub U u v).mp huv |>.2.2)

@[simp]
lemma ofSubgraph_sub (H : StampedSubgraph G S) (K : G.Subgraph) (hK : K ≤ H.sub) :
    (H.ofSubgraph K hK).sub = K := rfl

@[simp]
lemma induce_sub (H : StampedSubgraph G S) (U : Set V) (hU : U ⊆ H.sub.verts) :
    (H.induce U hU).sub = H.sub.induce U := rfl

lemma ofSubgraph_le (H : StampedSubgraph G S) (K : G.Subgraph) (hK : K ≤ H.sub) :
    H.ofSubgraph K hK ≤ H := by
  constructor
  · exact hK
  · intro e he
    have heK : e ∈ K.edgeSet := (H.ofSubgraph K hK).stamp_support e |>.mp he
    simp [ofSubgraph, heK]

lemma induce_le (H : StampedSubgraph G S) (U : Set V) (hU : U ⊆ H.sub.verts) :
    H.induce U hU ≤ H :=
  H.ofSubgraph_le _ _

end StampedSubgraph
end Section2
end CoulombR3

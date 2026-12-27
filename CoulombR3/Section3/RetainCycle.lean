import CoulombR3.Section3.RetainFree
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoreGraph Lag FirstEquality
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

namespace CoreGraph

lemma rim_size (h : c.IsCycle) : c.support.toFinset.card = c.length := by
  have v : c.support.toFinset = c.support.tail.toFinset := by
    ext i
    rw [List.mem_toFinset, List.mem_toFinset, c.mem_support_iff]
    exact or_iff_right_of_imp (fun e => e.symm ▸ c.end_mem_tail_support h.not_nil)
  rw [v,List.toFinset_card_of_nodup h.support_nodup,List.length_tail,Walk.length_support]
  omega

lemma cycle_size (h : c.IsCycle) : c.edges.toFinset.card = c.support.toFinset.card := by
  rw [List.toFinset_card_of_nodup h.edges_nodup,Walk.length_edges,rim_size h]

lemma on_walk (p : G.Walk x y) :
    p.edges.toFinset ⊆ innerEdges G p.support.toFinset := by
  intro e he
  obtain ⟨⟨i,j⟩,rfl⟩ := e.exists_rep
  have b : s(i,j) ∈ p.edges := List.mem_toFinset.mp he
  exact inner_iff.mpr ⟨p.edges_subset_edgeSet b,
    List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges b),
    List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges b)⟩

lemma no_chord (k : c.IsChordless) :
    c.edges.toFinset = innerEdges G c.support.toFinset := by
  refine Finset.Subset.antisymm (on_walk _) ?_
  intro e he
  obtain ⟨⟨i,j⟩,rfl⟩ := e.exists_rep
  obtain ⟨a,m,n⟩ := inner_iff.mp he
  exact List.mem_toFinset.mpr (k.mem_edges (List.mem_toFinset.mp m) (List.mem_toFinset.mp n) a)

lemma off_ring (r : Twice G) (h : c.IsCycle) (k : c.IsChordless) :
    Rooted (outside G c.support.toFinsetᶜ) c.support.toFinsetᶜ 1 :=
  r.outside_rank ⟨_,List.mem_toFinset.mpr c.start_mem_support⟩
    (by rw [← no_chord k,cycle_size h])

lemma full_with_chord (r : Twice G) (h : c.IsCycle) (a : G.Adj u v)
    (m : u ∈ c.support) (n : v ∈ c.support) (j : s(u,v) ∉ c.edges) :
    innerEdges G c.support.toFinset = insert s(u,v) c.edges.toFinset := by
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.insert_subset (inner_iff.mpr
    ⟨a,List.mem_toFinset.mpr m,List.mem_toFinset.mpr n⟩) (on_walk _)) ?_
  rw [Finset.card_insert_of_notMem (by simpa using j), cycle_size h]
  exact r.inner_bound ⟨_,List.mem_toFinset.mpr m⟩

lemma intersection (l : x ≠ y) (pp : p.IsPath) (pq : q.IsPath)
    (cy : (p.append q).IsCycle) :
    p.support.toFinset ∩ q.support.toFinset = {x,y} := by
  have t : (p.append q).support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
    ext; simp [mem_support_append_iff]
  have count := Finset.card_union_add_card_inter p.support.toFinset q.support.toFinset
  rw [← t, rim_size cy, length_append,
    List.toFinset_card_of_nodup pp.support_nodup, List.toFinset_card_of_nodup pq.support_nodup,
    length_support,length_support] at count
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_))
    (by rw [Finset.card_pair l]; omega)
  · simp
  · simp

end CoreGraph

end
end CoulombR3.Section3.TwoChords

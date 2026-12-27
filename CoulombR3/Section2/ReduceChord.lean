import CoulombR3.Section2.ReduceMove
import CoulombR3.Section2.SyncEndpoint
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
lemma prefix_le (A : G.Subgraph) (L R : List (Sym2 V)) :
    kruskalFold A L ≤ kruskalFold A (L ++ R) := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R e ih =>
    rw [← List.append_assoc]
    exact ih.trans (by unfold kruskalFold; rw [List.foldl_append (l:=L ++ R)]; exact kruskalStep_ge _ e)

lemma chord_path (w : Sym2 V → ℝ) {u v : V} (uv : A.Adj u v) :
    ∃ p : G.Walk v u, p.IsPath ∧ ∀ f ∈ p.edges,
      f ∈ (kruskalForest w A).edgeSet ∧ w s(u,v) ≤ w f := by
  have mem := (mem_sortedEdgesDesc_iff w A s(u,v)).mpr uv
  obtain ⟨L,R,eq⟩ := List.append_of_mem mem
  let P := L ++ [s(u,v)]
  have eq' : sortedEdgesDesc w A = P ++ R := by simp [P,eq]
  have lo (f) (hf : f ∈ P) : w s(u,v) ≤ w f := by
    have pair := sortedEdgesDesc_pairwise w A
    rw [eq,List.pairwise_append] at pair
    rcases List.mem_append.mp hf with h|h
    · exact pair.2.2 f h _ List.mem_cons_self
    · simp at h; rw [h]
  let T := kruskalFold A P
  have sub : T ≤ kruskalForest w A := by unfold kruskalForest; rw [eq']; exact prefix_le .. 
  have spec := kruskalFold_spec A P (fun f hf => (mem_sortedEdgesDesc_iff w A f).mp
    (by rw [eq']; exact List.mem_append_left _ hf))
  have adj : (subgraphOfEdgeList A P).Adj u v := ⟨uv,by simp [P]⟩
  have reach := (spec.2.2 ⟨u,A.edge_vert uv⟩ ⟨v,A.edge_vert uv.symm⟩).mpr
    (SimpleGraph.Adj.reachable adj)
  let p := reach.symm.some.toPath
  refine ⟨p.val.map T.hom,(Walk.isPath_map_iff_of_injective T.hom_injective).mpr p.property,?_⟩
  intro f hf
  have hf := (List.mem_iff_get.mp hf)
  have eqm := Walk.edges_map T.hom p.val
  have memp : f ∈ p.val.edges.map (Sym2.map T.hom) := by
    rw [← eqm]; exact List.mem_iff_get.mpr hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp memp
  have h : e ∈ T.coe.edgeSet := p.val.edges_subset_edgeSet he
  rw [Subgraph.edgeSet_coe] at h
  have hh : ∀ z ∈ (subgraphOfEdgeList A P).edgeSet, z ∈ P := by
    intro z
    induction z using Sym2.inductionOn with
    | _ i j => exact fun a => a.2
  have h' := Subgraph.edgeSet_mono spec.2.1 h
  refine ⟨Subgraph.edgeSet_mono sub h,lo _ ?_⟩
  exact hh _ h'

theorem sync_chord {q : Sym2 V → ℝ → ℝ} {w : Sym2 V → ℝ} {a b ε : ℝ} {k : ℕ}
    (safe : ¬ Test (· < ·) G q w k a b ε)
    (con : A.Connected) (sz : A.edgeSet.ncard ≤ k)
    (lo : ∀ f ∈ A.edgeSet, a < w f)
    (hi : graphNullity A.coe < 2 → ∀ f ∈ A.edgeSet, b < w f)
    {u v : V} (uv : A.Adj u v) (miss : s(u,v) ∉ (kruskalForest w A).edgeSet) :
    ∃ p : G.Walk v u, (Walk.cons (A.adj_sub uv) p).IsCycle ∧
      (∀ f ∈ p.edges, f ∈ (kruskalForest w A).edgeSet ∧ w s(u,v) ≤ w f) ∧
      cycleSpan q (insert s(u,v) p.edges.toFinset) (Finset.insert_nonempty ..) * w s(u,v) ≤ ε := by
  obtain ⟨p,hp,path⟩ := chord_path w uv
  have cyc := (Walk.cons_isCycle_iff p (A.adj_sub uv)).mpr
    ⟨hp,fun h => miss (path _ h).1⟩
  refine ⟨p,cyc,path,?_⟩
  let C := insert s(u,v) p.edges.toFinset
  have ne : C.Nonempty := Finset.insert_nonempty ..
  have loop : loopSet G C := ⟨u,_,cyc,by simp [C]⟩
  have sub : (↑C : Set _) ⊆ A.edgeSet := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact uv
    exact Subgraph.edgeSet_mono (kruskalForest_le w A) (path f (List.mem_toFinset.mp h)).1
  have eq : cycleMinWeight w C ne = w s(u,v) := by
    apply le_antisymm (Finset.inf'_le w (Finset.mem_insert_self ..))
    apply Finset.le_inf'
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · exact le_rfl
    exact (path f (List.mem_toFinset.mp h)).2
  by_contra! h
  apply safe
  refine ⟨C,loop,ne,by rw [eq]; exact h,?_⟩
  by_cases rank : 2 ≤ graphNullity A.coe
  · exact .inr ⟨A,con,sz,rank,sub,lo⟩
  · left
    have size := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at size
    exact ⟨size.trans sz,fun f hf => hi (not_le.mp rank) f (sub hf)⟩

end
end CoulombR3.Section2.Reduction




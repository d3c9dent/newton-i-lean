import CoulombR3.Section3.CoordinatesInstalled
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks
namespace Tree
variable {I : Type} [Fintype I] {F : SimpleGraph I} {z : I → I} {v x y w : I}

omit [Fintype I]
def ht (F : SimpleGraph I) (z : I → I) (v : I) := F.dist (z v) v

lemma shorter (ac : F.IsAcyclic) (a : F.Adj x y) {p : F.Walk v x} {q : F.Walk v y}
    (hp : p.IsPath) (hq : q.IsPath) (lt : p.length < q.length) : q = p.concat a := by
  apply ac.path_concat hp hq a
  by_contra m
  have r := ac.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq a m
  rw [ac.path_concat hq hp a.symm r,Walk.length_concat] at lt
  omega

lemma ancestor {r : I} (ac : F.IsAcyclic) (a : F.Adj x y)
    (h : (F.deleteEdges {s(x,y)}).Reachable r x) : F.dist r x < F.dist r y := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  have u := hp.mapLe (deleteEdges_le _)
  have reach : F.Reachable r x := ⟨p.mapLe (deleteEdges_le _)⟩
  obtain ⟨q,hq,dq⟩ := reach.exists_path_of_dist
  have eq : p.mapLe (deleteEdges_le _) = q :=
    congrArg Subtype.val ((ac.subsingleton_path _ _).elim ⟨_,u⟩ ⟨_,hq⟩)
  obtain ⟨k,hk,dk⟩ := (reach.trans a.reachable).exists_path_of_dist
  by_contra! l
  have s := lt_of_le_of_ne l (ac.dist_ne_of_adj a reach).symm
  rw [← dq,← dk] at s
  have e := shorter ac a.symm hk hq s
  have m : s(x,y) ∈ (p.mapLe (deleteEdges_le _)).edges := by
    rw [eq,e,Walk.edges_concat,Sym2.eq_swap]
    simp
  rw [Walk.edges_mapLe_eq_edges] at m
  have n := p.edges_subset_edgeSet m
  rw [edgeSet_deleteEdges] at n
  exact n.2 rfl

lemma predecessor (ass : Assignment F z) (ac : F.IsAcyclic)
    (a : F.Adj x y) (l : ht F z x < ht F z y) (b : F.Adj w y) (r : ht F z w < ht F z y) :
    x = w := by
  unfold ht at l r
  rw [ass.2 x y a.reachable] at l
  rw [ass.2 w y b.reachable] at r
  obtain ⟨q,hq,dq⟩ := (ass.1 y).symm.exists_path_of_dist
  obtain ⟨p,hp,dp⟩ := ((ass.1 y).symm.trans a.symm.reachable).exists_path_of_dist
  obtain ⟨k,hk,dk⟩ := ((ass.1 y).symm.trans b.symm.reachable).exists_path_of_dist
  rw [← dp,← dq] at l
  rw [← dk,← dq] at r
  exact (Walk.concat_inj ((shorter ac a hp hq l).symm.trans (shorter ac b hk hq r))).choose

lemma entrance (ass : Assignment F z) (ne : y ≠ z y) :
    ∃ x, F.Adj x y ∧ ht F z x < ht F z y := by
  obtain ⟨q,_,len⟩ := (ass.1 y).exists_path_of_dist
  generalize e : z y = r at q len ne
  cases q with
  | nil => contradiction
  | @cons y x r a p =>
    rw [Walk.length_cons] at len
    refine ⟨x,a.symm,?_⟩
    unfold ht
    rw [ass.2 x y a.symm.reachable,e,dist_comm,dist_comm (u:=r),← len]
    exact Nat.lt_succ_of_le (dist_le p)
end Tree

end
end CoulombR3.Section3.Coordinates

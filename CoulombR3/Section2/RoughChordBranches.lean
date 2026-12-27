import CoulombR3.Section2.RoughExteriorFour

open Set SimpleGraph
open scoped BigOperators Sym2

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

/-- Split the actual chord path at a vertex of minimum root depth.
The reversed initial segment and the terminal segment both point
outward. Their edges partition the original path. -/
theorem rough_chord_outward_branches (a b : V) :
    ∃ (v : V) (hv : v ∈ (treePath U hU a b).support),
      let left := ((treePath U hU a b).takeUntil v hv).reverse
      let right := (treePath U hU a b).dropUntil v hv
      U.dist root a = U.dist root v + left.length ∧
      U.dist root b = U.dist root v + right.length ∧
      (treePath U hU a b).edges = left.edges.reverse ++ right.edges := by
  classical
  let p := treePath U hU a b
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image p.support.toFinset (U.dist root)
    ⟨a,List.mem_toFinset.mpr p.start_mem_support⟩
  have hv' := List.mem_toFinset.mp hv
  let l := (p.takeUntil v hv').reverse
  let r := p.dropUntil v hv'
  have hpath := treePath_isPath U hU a b
  have hl : l.IsPath := (hpath.takeUntil hv').reverse
  have hr : r.IsPath := hpath.dropUntil hv'
  have hL : l.length = U.dist v a := by rw [eq_treePath_of_isPath U hU hl,treePath_length]
  have hR : r.length = U.dist v b := by rw [eq_treePath_of_isPath U hU hr,treePath_length]
  refine ⟨v,hv',?_,?_,?_⟩
  · apply rough_rooted_of_min_depth U hU root l _ hL
    intro w hw
    apply hmin
    apply List.mem_toFinset.mpr
    exact p.support_takeUntil_subset_support hv' (List.mem_reverse.mp (Walk.support_reverse .. ▸ hw))
  · apply rough_rooted_of_min_depth U hU root r _ hR
    exact fun w hw => hmin w (List.mem_toFinset.mpr (p.support_dropUntil_subset_support hv' hw))
  · change p.edges = l.edges.reverse ++ r.edges
    rw [show l.edges = (p.takeUntil v hv').edges.reverse from Walk.edges_reverse (p.takeUntil v hv')]
    simpa only [List.reverse_reverse,Walk.edges_append] using
      (congrArg Walk.edges (p.take_spec hv')).symm

/-- An exterior edge is one for which at least one endpoint is free. -/
noncomputable def roughExteriorEdge (free : V → Prop) (e : Sym2 V) : Bool :=
  @decide (∃ v ∈ e, free v) (Classical.propDecidable _)

theorem rough_outward_exterior_edge_count {a b : V} (p : U.Walk a b)
    (hout : U.dist root b = U.dist root a + p.length)
    (free : V → Prop) [DecidablePred free]
    (hclosed : ∀ v, ¬ free v → ∀ u ∈ (treePath U hU root v).support, ¬ free u) :
    p.edges.countP (roughExteriorEdge free) =
      ((Finset.range p.length).filter (fun j => free (p.getVert (j+1)))).card := by
  classical
  let f (i : Fin p.length) := s(p.getVert i.val,p.getVert (i.val+1))
  have hlist : p.edges = List.ofFn f := by
    apply List.ext_getElem
    · simp
    · intro n hn hn'
      rw [Walk.getElem_edges, List.getElem_ofFn]
  rw [hlist,List.countP_ofFn]
  have hTest (i : Fin p.length) : roughExteriorEdge free (f i) = true ↔
      free (p.getVert (i.val+1)) := by
    unfold roughExteriorEdge f
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨v,hv,h⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · by_contra! hh
        exact rough_fixed_prefix_on_outward p hout free hclosed (Nat.le_succ _)
          (by omega) hh h
      · exact h
    · exact fun h => ⟨_,Sym2.mem_iff.mpr (Or.inr rfl),h⟩
  let S : Finset (Fin p.length) := Finset.univ.filter (fun i => roughExteriorEdge free (f i))
  have hS : S.map Fin.valEmbedding = (Finset.range p.length).filter
      (fun j => free (p.getVert (j+1))) := by
    ext j
    simp only [S,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,
      Fin.valEmbedding_apply,hTest]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hl,hf⟩
      exact ⟨⟨j,hl⟩,hf,rfl⟩
  change S.card = _
  rw [← hS,Finset.card_map]

/-- The eight-exterior-edge condition on the actual chord path yields
an outward four-edge segment with two free ordinary pins. -/
theorem rough_chord_exterior_pairs (a b : V)
    (free : V → Prop) [DecidablePred free]
    (hclosed : ∀ v, ¬ free v → ∀ u ∈ (treePath U hU root v).support, ¬ free u)
    (hcount : 8 ≤ (treePath U hU a b).edges.countP (roughExteriorEdge free))
    (H : SimpleGraph V) (hm : ∀ {v x y : V}, H.Adj v x → H.Adj v y → x = y) :
    ∃ (S : RoughOutwardFour U hU root) (j k : Fin 4),
      (S.last = a ∨ S.last = b) ∧ (∀ l : Fin 4, free (S.child l)) ∧
      S.walk.edges ⊆ (treePath U hU a b).edges ∧
      ¬ H.Adj (S.walk.getVert j) (S.child j) ∧
      ¬ H.Adj (S.walk.getVert k) (S.child k) ∧
      j.val < k.val ∧ k.val ≤ j.val+2 := by
  classical
  obtain ⟨v,hv,hl,hr,he⟩ := rough_chord_outward_branches (U := U) (hU := hU) (root := root) a b
  let left := ((treePath U hU a b).takeUntil v hv).reverse
  let right := (treePath U hU a b).dropUntil v hv
  let p : (i : Fin 2) → U.Walk v (Fin.cases a (fun _ => b) i) := Fin.cases left (fun _ => right)
  have hout : ∀ i, U.dist root (Fin.cases a (fun _ => b) i) = U.dist root v + (p i).length := by
    refine Fin.cases hl ?_
    exact fun _ => hr
  rw [he,List.countP_append,List.countP_reverse,
    rough_outward_exterior_edge_count _ hl free hclosed,
    rough_outward_exterior_edge_count _ hr free hclosed] at hcount
  have hcnt : 8 ≤ ∑ i : Fin 2, ((Finset.range (p i).length).filter
      (fun j => free ((p i).getVert (j+1)))).card := by
    rw [Fin.sum_univ_two]
    exact hcount
  obtain ⟨i,S,j,k,hlast,hfree,hEdges,hj,hk,hjk,hgap⟩ :=
    rough_exterior_choose_pairs p hout free hclosed hcnt H hm
  refine ⟨S,j,k,?_,hfree,?_,hj,hk,hjk,hgap⟩
  · rw [hlast]
    exact Fin.cases (Or.inl rfl) (fun _ => Or.inr rfl) i
  · intro e h
    have hh := hEdges h
    rw [he,List.mem_append,List.mem_reverse]
    exact Fin.cases (fun he => Or.inl he) (fun _ he => Or.inr he) i hh

/-- In a subgraph of a tree every reachable pair still uses its
original path, so deleting any edge of that path separates the pair. -/
theorem rough_missing_tree_edge_separates (G : SimpleGraph V) (hG : G ≤ U)
    (a b : V) {e : Sym2 V} (he : e ∈ (treePath U hU a b).edges)
    (hmissing : e ∉ G.edgeSet) : ¬ G.Reachable a b := by
  intro hr
  obtain ⟨w,hw⟩ := hr.exists_isPath
  have hq : w.mapLe hG = treePath U hU a b :=
    eq_treePath_of_isPath U hU ((Walk.isPath_mapLe hG).2 hw)
  apply hmissing
  apply w.edges_subset_edgeSet
  rwa [← Walk.edges_mapLe_eq_edges (h := hG),hq]

/-- A cut along an outward chord branch disconnects its terminal
endpoint from both the original root and the opposite endpoint. -/
theorem rough_exterior_cut_disconnects {a b : V} (S : RoughOutwardFour U hU root)
    (hEnd : S.last = a) (hChord : S.walk.edges ⊆ (treePath U hU a b).edges)
    (G : SimpleGraph V) (hG : G ≤ U)
    {e : Sym2 V} (he : e ∈ S.walk.edges) (hmissing : e ∉ G.edgeSet) :
    ¬ G.Reachable a root ∧ ¬ G.Reachable a b := by
  have hroot (e : Sym2 V) (he : e ∈ S.walk.edges) : e ∈ (treePath U hU root S.last).edges := by
    let p := (treePath U hU root S.first).append S.walk
    have hlen : p.length = U.dist root S.last := by
      rw [Walk.length_append,treePath_length,S.length_eq,S.rooted]
    have hp : p = treePath U hU root S.last :=
      eq_treePath_of_isPath U hU (p.isPath_of_length_eq_dist hlen)
    rw [← hp,Walk.edges_append,List.mem_append]
    exact Or.inr he
  have ha : ¬ G.Reachable root a := by
    apply rough_missing_tree_edge_separates (hU := hU) G hG root a _ hmissing
    rw [← hEnd]
    exact hroot e he
  exact ⟨fun h => ha h.symm, rough_missing_tree_edge_separates (hU := hU) G hG a b (hChord he) hmissing⟩

/-- The terminal vertex and an opposite endpoint farther than four
edges never belong to the discarded interior of an exterior cut. -/
theorem rough_exterior_cut_keeps_endpoints (S : RoughOutwardFour U hU root)
    (opp : V) (hopp : 4 < U.dist opp S.last) (i j : Fin 4) :
    S.last ∉ S.discarded i j ∧ opp ∉ S.discarded i j := by
  constructor
  · rintro ⟨k,_,hk,he⟩
    have hd := S.walk_root_depth (k := k) (by have := j.isLt; omega)
    rw [he,S.rooted] at hd
    have := j.isLt
    omega
  · rintro ⟨k,_,_,he⟩
    have h := U.dist_le (S.walk.drop k)
    rw [Walk.drop_length,S.length_eq,he] at h
    omega

end CoulombR3.Section2

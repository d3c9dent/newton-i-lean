import CoulombR3.Section2.RoughFixedExterior

open Set SimpleGraph
open scoped Sym2

namespace CoulombR3.Section2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}

private theorem depth_le_of_root_path {x y : V} (hx : x ∈ (treePath U hU root y).support) :
    U.dist root x ≤ U.dist root y := by
  have h := (treePath U hU root y).length_takeUntil_le_length hx
  rw [eq_treePath_of_isPath U hU ((treePath_isPath U hU root y).takeUntil hx),
    treePath_length,treePath_length] at h
  exact h

private theorem root_path_tail_outward {x y : V} (hx : x ∈ (treePath U hU root y).support) :
    U.dist root y = U.dist root x + ((treePath U hU root y).dropUntil x hx).length := by
  have h := congrArg Walk.length ((treePath U hU root y).take_spec hx)
  rw [Walk.length_append,eq_treePath_of_isPath U hU ((treePath_isPath U hU root y).takeUntil hx),
    treePath_length,treePath_length] at h
  exact h.symm

/-- The tail of an outward cut is past the fork of the chord. In
particular, every discarded vertex lies off the opposite root path. -/
theorem rough_exterior_interior_off_opposite
    (S : RoughOutwardFour U hU root) {opp : V}
    (hChord : S.walk.edges ⊆ (treePath U hU S.last opp).edges)
    {k : ℕ} (hk : 0 < k) (hk₄ : k ≤ 4) :
    S.walk.getVert k ∉ (treePath U hU root opp).support := by
  let x := S.walk.getVert k
  let y := S.walk.getVert (k-1)
  intro hop
  have hStep : s(y,x) ∈ S.walk.edges := by
    apply S.walk.mk_mem_edges_iff_exists.mpr
    refine ⟨k-1,by rw [S.length_eq]; omega,?_⟩
    dsimp only [x,y]
    rw [show k-1+1=k by omega]
  have hy : y ∈ (treePath U hU S.last opp).support :=
    (treePath U hU S.last opp).fst_mem_support_of_mem_edges (hChord hStep)
  let P := (treePath U hU root S.first).append S.walk
  have hP : P = treePath U hU root S.last := by
    apply eq_treePath_of_isPath U hU
    apply P.isPath_of_length_eq_dist
    rw [Walk.length_append,treePath_length,S.length_eq,S.rooted]
  have hlast : x ∈ (treePath U hU root S.last).support := by
    rw [← hP,Walk.mem_support_append_iff]
    exact Or.inr (S.walk.getVert_mem_support k)
  let l := (treePath U hU root S.last).dropUntil x hlast
  let r := (treePath U hU root opp).dropUntil x hop
  have hJoin := treePath_support_subset_of_walk U hU (l.reverse.append r) y hy
  rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hJoin
  have hAbove : U.dist root y < U.dist root x := by
    change U.dist root (S.walk.getVert (k-1)) < U.dist root (S.walk.getVert k)
    rw [S.walk_root_depth (by omega),S.walk_root_depth hk₄]
    omega
  rcases hJoin with h | h
  · have h' := rough_band_start_ancestor U hU l (root_path_tail_outward hlast) h
    exact (not_le_of_gt hAbove) (depth_le_of_root_path h')
  · have h' := rough_band_start_ancestor U hU r (root_path_tail_outward hop) h
    exact (not_le_of_gt hAbove) (depth_le_of_root_path h')

/-- Every discarded interior vertex of an exterior segment has degree
two in the tree reduced to the root and the two retained chord endpoints. -/
theorem rough_exterior_interior_degree
    (S : RoughOutwardFour U hU root) {opp : V}
    (hSpan : ∀ v, v ∈ (treePath U hU root S.last).support ∨
                  v ∈ (treePath U hU root opp).support)
    (hChord : S.walk.edges ⊆ (treePath U hU S.last opp).edges)
    {k : ℕ} (hk : 0 < k) (hk₄ : k < 4) :
    U.degree (S.walk.getVert k) = 2 := by
  classical
  let x := S.walk.getVert k
  let y := S.walk.getVert (k-1)
  let z := S.walk.getVert (k+1)
  have hOff : x ∉ (treePath U hU root opp).support := rough_exterior_interior_off_opposite S hChord hk hk₄.le
  have hy : U.Adj x y := by
    have h := S.walk.adj_getVert_succ (i := k-1) (by rw [S.length_eq]; omega)
    rw [show k-1+1=k by omega] at h
    exact h.symm
  have hz : U.Adj x z := S.walk.adj_getVert_succ (i := k) (by rw [S.length_eq]; omega)
  have dy : U.dist root y + 1 = U.dist root x := by
    dsimp only [x,y]
    rw [S.walk_root_depth (by omega),S.walk_root_depth hk₄.le]
    omega
  have dz : U.dist root z = U.dist root x + 1 := by
    dsimp only [x,z]
    rw [S.walk_root_depth (by omega),S.walk_root_depth hk₄.le]
    omega
  have hzx : z ∈ (treePath U hU root S.last).support := by
    rcases hSpan z with hzL | hzR
    · exact hzL
    · have hp : x = treeParent U hU root z (by omega) :=
        (exists_unique_treeParent U hU root z (by omega)).unique ⟨hz.symm,dz.symm⟩
          (treeParent_spec U hU root z (by omega))
      have hmem := rough_parent_path_subset U hU (show 0 < U.dist root z by omega)
        ((treePath U hU root (treeParent U hU root z (by omega))).end_mem_support)
      have hconv := rough_treePath_convex U hU (treePath U hU root opp).start_mem_support hzR
      rw [← hp] at hmem
      exact (hOff (hconv hmem)).elim
  have hNeighbors : U.neighborFinset x = {y,z} := by
    ext v
    simp only [mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases hU.dist_eq_dist_add_one_of_adj root h with hv | hv
      · left
        exact (exists_unique_treeParent U hU root x (by omega)).unique ⟨h,hv.symm⟩ ⟨hy,dy⟩
      · right
        have hvL : v ∈ (treePath U hU root S.last).support := by
          rcases hSpan v with hvL | hvR
          · exact hvL
          · have hp : treeParent U hU root v (by omega) = x :=
              (exists_unique_treeParent U hU root v (by omega)).unique
                (treeParent_spec U hU root v (by omega)) ⟨h.symm,hv.symm⟩
            have hmem := rough_parent_path_subset U hU (show 0 < U.dist root v by omega)
              ((treePath U hU root (treeParent U hU root v (by omega))).end_mem_support)
            have hconv := rough_treePath_convex U hU (treePath U hU root opp).start_mem_support hvR
            rw [hp] at hmem
            exact (hOff (hconv hmem)).elim
        exact rough_root_depth_injective U hU root S.last hvL hzx (hv.trans dz.symm)
    · rintro (rfl | rfl)
      · exact hy
      · exact hz
  change U.degree x = 2
  rw [← card_neighborFinset_eq_degree,hNeighbors]
  have hne : y ≠ z := by
    intro h
    rw [h] at dy
    omega
  simp [hne]


/-- In the actual span of a root and two endpoints, every vertex lies
on one of the two paths from the root. -/
theorem rough_chord_span_root_paths (D : SimpleGraph V) (hD : D.IsTree) (r a b : V) :
    let S : Finset V := {r,a,b}
    let G := spanTree D hD r S
    let hRoot := spanTree_isTree D hD r S (Finset.mem_insert_self _ _)
    let r' : {v // v ∈ spanVerts D hD r S} := ⟨r,subset_spanVerts D hD r S (Finset.mem_insert_self _ _)⟩
    let a' : {v // v ∈ spanVerts D hD r S} := ⟨a,subset_spanVerts D hD r S (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
    let b' : {v // v ∈ spanVerts D hD r S} := ⟨b,subset_spanVerts D hD r S (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    ∀ v, v ∈ (treePath G hRoot r' a').support ∨ v ∈ (treePath G hRoot r' b').support := by
  classical
  intro S G hRoot r' a' b' v
  let f : G →g D := ⟨Subtype.val,fun h => h⟩
  have hBack (w : {x // x ∈ spanVerts D hD r S})
      (hw : v.val ∈ (treePath D hD r w.val).support) :
      v ∈ (treePath G hRoot r' w).support := by
    let p := treePath G hRoot r' w
    have hlen : (p.map f).length = D.dist r w.val := by
      rw [Walk.length_map]
      change (treePath G hRoot r' w).length = _
      rw [treePath_length,spanTree_dist]
    have he : p.map f = treePath D hD r w.val :=
      eq_treePath_of_isPath D hD ((p.map f).isPath_of_length_eq_dist hlen)
    rw [← he,Walk.support_map,List.mem_map] at hw
    obtain ⟨u,hu,heq⟩ := hw
    exact Subtype.ext heq ▸ hu
  obtain ⟨endpt,hEnd,hMem⟩ := Finset.mem_biUnion.mp v.property
  rw [List.mem_toFinset] at hMem
  change endpt ∈ ({r,a,b} : Finset V) at hEnd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hEnd
  rcases hEnd with hEnd | hEnd | hEnd
  · rw [hEnd] at hMem
    have h : treePath D hD r r = Walk.nil := (eq_treePath_of_isPath D hD Walk.IsPath.nil).symm
    rw [h,Walk.support_nil,List.mem_singleton] at hMem
    have he : v = r' := Subtype.ext hMem
    rw [he]
    exact Or.inl (treePath G hRoot r' a').start_mem_support
  · rw [hEnd] at hMem
    exact Or.inl (hBack a' hMem)
  · rw [hEnd] at hMem
    exact Or.inr (hBack b' hMem)

end CoulombR3.Section2

import CoulombR3.Section2.RoughFullShort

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

include hU in
private theorem fork_depth {x y : V} (p : U.Walk x y)
    (hout : U.dist root y = U.dist root x + p.length)
    (n : ℕ) (hn : n ≤ p.length) : U.dist root (p.getVert n) = U.dist root x + n := by
  classical
  let path := (treePath U hU root x).append p
  have hlen : path.length = U.dist root y := by
    rw [Walk.length_append,treePath_length,← hout]
  have he := geodesic_getVert_dist U hU root y path hlen
    (i := (treePath U hU root x).length + n) (by simp [path,Walk.length_append,hn])
  change U.dist root (((treePath U hU root x).append p).getVert
    ((treePath U hU root x).length + n)) = _ at he
  rwa [Walk.getVert_append, ite_eq_right (by omega), Nat.add_sub_cancel_left,treePath_length] at he


private theorem fork_off {x y z : V} (p : U.Walk x y)
    (hout : U.dist root y = U.dist root x + p.length)
    (hChord : p.support ⊆ (treePath U hU y z).support)
    {i : ℕ} (hi : i < p.length) :
    p.getVert (i+1) ∉ (treePath U hU root z).support := by
  let v := p.getVert (i+1)
  let w := p.getVert i
  intro hop
  have hy : w ∈ (treePath U hU y z).support := hChord (p.getVert_mem_support _)
  let P := (treePath U hU root x).append p
  have hP : P = treePath U hU root y := by
    apply eq_treePath_of_isPath U hU
    apply P.isPath_of_length_eq_dist
    rw [Walk.length_append,treePath_length,hout]
  have hlast : v ∈ (treePath U hU root y).support := by
    rw [← hP,Walk.mem_support_append_iff]
    exact Or.inr (p.getVert_mem_support _)
  let l := (treePath U hU root y).dropUntil v hlast
  let r := (treePath U hU root z).dropUntil v hop
  have hJoin := treePath_support_subset_of_walk U hU (l.reverse.append r) w hy
  rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hJoin
  have hAbove : U.dist root w < U.dist root v := by
    unfold w v
    rw [fork_depth (hU := hU) p hout i hi.le,fork_depth (hU := hU) p hout (i+1) hi]
    omega
  rcases hJoin with h | h
  · have h' := rough_band_start_ancestor U hU l (root_path_tail_outward hlast) h
    exact (not_le_of_gt hAbove) (depth_le_of_root_path h')
  · have h' := rough_band_start_ancestor U hU r (root_path_tail_outward hop) h
    exact (not_le_of_gt hAbove) (depth_le_of_root_path h')

set_option maxHeartbeats 1800000 in
theorem rough_fork (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root a b : V)
    (hne : a ≠ b) (hn : ¬ U.Adj a b) :
    ∃ (n : Fin 2 → ℕ) (path : (k : Fin 2) → Fin (n k+1) → V),
      let c := fun k (i : Fin (n k)) => path k i.succ
      let last := fun k => path k (Fin.last (n k))
      last 0 = a ∧ last 1 = b ∧ 2 ≤ Fintype.card (Σ k, Fin (n k)) ∧
      path 0 0 = path 1 0 ∧ Function.Injective (fun j : Σ k, Fin (n k) => c j.1 j.2) ∧
      (∀ k j, path k j ∈ chordCycleVerts U hU s(a,b)) ∧
      (∀ k j, c k j ∉ (treePath U hU root (last (1-k))).support) ∧
      ∃ depth : ∀ k j, 0 < U.dist root (c k j),
        ∀ k j, treeParent U hU root (c k j) (depth k j) = path k j.castSucc := by
  obtain ⟨x,hx,hl,hr,he⟩ := rough_chord_outward_branches (U := U) (hU := hU) (root := root) a b
  let l := ((treePath U hU a b).takeUntil x hx).reverse
  let r := (treePath U hU a b).dropUntil x hx
  let ends : Fin 2 → V := ![a,b]
  let p : ∀ k : Fin 2, U.Walk x (ends k) := Fin.cases l (Fin.cases r (fun i => Fin.elim0 i))
  have hout (k) : U.dist root (ends k) = U.dist root x + (p k).length := by
    fin_cases k
    · exact hl
    · exact hr
  have sub (k) : (p k).support ⊆ (treePath U hU a b).support := by
    fin_cases k
    · change l.support ⊆ _
      unfold l
      rw [Walk.support_reverse]
      exact fun _ h => (treePath U hU a b).support_takeUntil_subset_support hx (List.mem_reverse.mp h)
    · exact (treePath U hU a b).support_dropUntil_subset_support hx
  have orient (k : Fin 2) : (p k).support ⊆ (treePath U hU (ends k) (ends (1-k))).support := by
    fin_cases k
    · exact sub 0
    · change (p 1).support ⊆ (treePath U hU b a).support
      rw [← treePath_reverse U hU a b,Walk.support_reverse]
      exact fun _ h => List.mem_reverse.mpr (sub _ h)
  let n := fun k => (p k).length
  let path := fun k (j : Fin (n k+1)) => (p k).getVert j.val
  let c := fun k (i : Fin (n k)) => path k i.succ
  have last (k) : path k (Fin.last (n k)) = ends k := by
    simp [path,n]
  have off (k j) : c k j ∉ (treePath U hU root (ends (1-k))).support :=
    fork_off (p k) (hout k) (orient k) j.isLt
  have own (k j) : c k j ∈ (treePath U hU root (ends k)).support := by
    let P := (treePath U hU root x).append (p k)
    have eq : P = treePath U hU root (ends k) := by
      apply eq_treePath_of_isPath U hU
      apply P.isPath_of_length_eq_dist
      rw [Walk.length_append,treePath_length,hout]
    rw [← eq,Walk.mem_support_append_iff]
    exact Or.inr ((p k).getVert_mem_support _)
  have dep (k j) : U.dist root (c k j) = U.dist root x + (j.val+1) :=
    fork_depth (hU := hU) (p k) (hout k) _ j.isLt
  have depth (k j) : 0 < U.dist root (c k j) := by rw [dep]; omega
  refine ⟨n,path,last 0,last 1,?_,?_,?_,?_,?_,depth,?_⟩
  · have h : 2 ≤ U.dist a b := by
      by_contra! lt
      rcases (show U.dist a b = 0 ∨ U.dist a b = 1 by omega) with hz|ho
      · exact hne ((U.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
          (not_not.mpr (hU.connected a b)))
      exact hn (U.dist_eq_one_iff_adj.mp ho)
    have eq := congrArg List.length he
    simp only [List.length_append,List.length_reverse,Walk.length_edges,treePath_length] at eq
    rw [Fintype.card_sigma,Fin.sum_univ_two,Fintype.card_fin,Fintype.card_fin]
    exact h.trans_eq eq
  · simp [path]
  · rintro ⟨k,i⟩ ⟨m,j⟩ heq
    change c k i = c m j at heq
    by_cases h : k = m
    · subst m
      have d := congrArg (U.dist root) heq
      rw [dep,dep] at d
      rw [show i = j from Fin.ext (by omega)]
    have hh : m = 1-k := by fin_cases k <;> fin_cases m <;> first | rfl | contradiction
    subst m
    exact (off k i (heq.symm ▸ own _ j)).elim
  · intro k j
    exact List.mem_toFinset.mpr (sub k ((p k).getVert_mem_support j.val))
  · intro k j
    dsimp only
    rw [last]
    exact off k j
  · intro k j
    refine (exists_unique_treeParent U hU root _ (depth k j)).unique
      (treeParent_spec _ _ _ _ _) ⟨((p k).adj_getVert_succ j.isLt).symm,?_⟩
    change U.dist root ((p k).getVert j.val) + 1 = U.dist root (c k j)
    rw [dep,fork_depth (hU := hU) (p k) (hout k) _ j.isLt.le]
    omega
end CoulombR3.Section2

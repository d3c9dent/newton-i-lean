import CoulombR3.Section2.ReduceSwap
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) spliceLiveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def firstPrune (D M : SimpleGraph V) (o : V) (S : Finset (Live D M))
    (Q : List (M.ConnectedComponent × Live D M)) :=
  Pruned left right (some (M.connectedComponentMk o)) Finset.univ S Q

lemma advance {o : Option M.ConnectedComponent} {i j L w a b}
    (s : Schedule D M o w a b i K L j) : i ≤ j ∧ j ≤ i+L.length := by
  induction s with
  | stop => simp
  | @batch i S C Q K B T L j run cl link core ready tk ac ch tail ih =>
    obtain ⟨e,he,_⟩ := link
    let r : active B := al ⟨e,he⟩
    let v := if u : ∃ y : active B, o = some y.val then u.choose else r
    have fixed (x : active B) (h : o = some x.val) : x = v := by
      have u : ∃ y : active B, o = some y.val := ⟨x,h⟩
      unfold v
      rw [dif_pos u]
      exact Subtype.ext (Option.some.inj (h.symm.trans u.choose_spec))
    have low (x : active B) (n : x ≠ v) : 2 ≤ deg (al (K:=B)) ar x := by
      rw [active_deg]
      obtain ⟨f,m,t⟩ := active_iff.mp x.property
      exact core _ m _ t (fun a => n (fixed x a))
    have count : (active B).card ≤ B.card := by
      have t := Finset.sum_le_sum (s:=Finset.univ.erase v)
        (fun x m => low x (Finset.mem_erase.mp m).1)
      have u := Finset.sum_erase_add Finset.univ (deg (al (K:=B)) ar) (Finset.mem_univ v)
      rw [hand,Fintype.card_coe] at u
      simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ,Fintype.card_coe] at t
      obtain ⟨f,m,z⟩ := active_iff.mp v.property
      rw [active_deg] at u
      have := deg_pos m z
      omega
    have ne : (B \ T).Nonempty := by
      by_contra n
      have sub : B ⊆ T := fun f h => Classical.byContradiction fun a =>
        n ⟨f,Finset.mem_sdiff.mpr ⟨h,a⟩⟩
      exact count.not_gt (sparse_of_forest ac B (active B) sub ⟨_,v.property⟩
        (fun f hf => ⟨(al (K:=B) ⟨f,hf⟩).property,(ar (K:=B) ⟨f,hf⟩).property⟩))
    have := Finset.card_pos.mpr ne
    simp only [List.length_append,List.length_map,Finset.length_toList]
    omega

theorem continuous_seed (hc : G.Connected) (ca : A.Connected) (o : A.verts)
    (ms : M ≤ G) (m : Matching M) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (I : SimpleGraph A.verts) (isub : I ≤ A.coe)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (peak : Peak A.coe I (w ∘ embedEdge A))
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ e ∉ I.edgeSet) :
    ∃ (X : List (Sym2 V)) (Y : List (Sym2 A.verts)) (P : List (Sym2 V)) (j : ℕ), j ≤ X.length ∧ ScheduledInternal A.coe I (w ∘ embedEdge A) a b j p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := trim G A.spanningCoe P
      let R := restoreBridges A.spanningCoe P ⊔ M
      let L := X ++ Z
      (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic ∧
      (∃ S Q, firstPrune D R o.val S Q ∧
        Schedule D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j) ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T := by

  let P := (Set.toFinite A.spanningCoe.edgeSet).toFinset.toList
  have pac : (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic := by
    have eq : A.spanningCoe.deleteEdges {e | e ∈ P} = ⊥ := by
      ext x y
      simp [deleteEdges_adj,P]
    rw [eq]
    exact isAcyclic_bot
  let D := trim G A.spanningCoe P
  let T := restoreBridges A.spanningCoe P
  let R := T ⊔ M
  obtain ⟨dc,_,_,ranks⟩ := remove_internal hc A.spanningCoe_le P pac
  have h := restored_exterior ca o ms m sep P pac
  have prot := priority_protected D R (disjoint_forest
    (restoreBridges_isAcyclic_and_reachable _ _ pac).1 m
    (fun x y z a t => sep x y a (A.edge_vert (restoreBridges_le _ _ t)))) w
  obtain ⟨X,out,dx,bx,keep,_,tree⟩ := scheduled_forest dc h.2.1 _ prot (some o.val) a b 0
  have ext (e) (he : e ∈ X) : e ∉ A.edgeSet ∧ e ∈ G.edgeSet := by
    have u := scheduled_mem out e he
    exact ⟨h.2.2.2.1 ⟨e,u⟩,edgeSet_mono h.1 u.1⟩
  obtain ⟨S,Q,j,pq,s,roots⟩ := out
  have endj := (advance s).2
  obtain ⟨Y,pat,nd,mem,ac,sz⟩ := scheduled_internal ca.coe isub (w ∘ embedEdge A)
    peak a b j p pr
  let Z := Y.map (embedEdge A)
  have len : Z.length ≤ 2*graphNullity A.spanningCoe := by
    unfold Z; rw [List.length_map]
    exact sz.trans (Nat.mul_le_mul_left _ (embed_rank ca))
  have ins (e) (he : e ∈ Z) : e ∈ A.spanningCoe.edgeSet := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [Subgraph.edgeSet_spanningCoe]
    have u := (mem f hf).1
    rw [Subgraph.edgeSet_coe] at u
    exact u

  obtain ⟨acy,t,id⟩ := swap_restore hc A.spanningCoe_le P X Z pac
    (embed_acyclic A Y ac) ext ins dx (nd.map (embed_inj A))
    tree
  refine ⟨X,Y,P,j,by simpa using endj,pat,pac,⟨S,Q,pq,s⟩,fun e m => (ext e m).1,
    List.nodup_append.mpr ⟨dx,nd.map (embed_inj A),?_⟩,?_,?_,?_,acy,t,id⟩
  · intro e he f hf eq
    subst f
    exact (ext e he).1 (ins _ hf)
  · rw [List.length_append]
    change X.length ≤ 2*graphNullity D at bx
    change graphNullity D + graphNullity A.spanningCoe = graphNullity G at ranks
    change X.length + Z.length ≤ _
    omega
  · intro x y a
    rw [deleteEdges_adj]
    refine ⟨ms a,?_⟩
    intro n
    rcases List.mem_append.mp n with u|u
    · exact ((deleteEdges_adj ..).mp (keep (Or.inr a))).2 u
    exact sep _ _ a (A.edge_vert (ins _ u))
  intro e he
  have u := edgeSet_mono isub he
  rw [Subgraph.edgeSet_coe] at u
  have memA : embedEdge A e ∈ A.spanningCoe.edgeSet := u
  rw [edgeSet_deleteEdges]
  refine ⟨A.edgeSet_subset u,?_⟩
  intro h
  rcases List.mem_append.mp h with x|y
  · exact (ext _ x).1 memA
  exact (mem e ((List.mem_map_of_injective (embed_inj A)).mp y)).2 he


end Blocks
end
end CoulombR3.Section2.Reduction





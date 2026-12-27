import CoulombR3.Section2.ReduceOuter
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) seedIndexedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
def remaining (L : List (Live D M)) := Finset.univ \ L.toFinset
lemma remaining_eq (sub : M ≤ D) (L : List (Live D M)) :
    liftGraph (remaining L) = D.deleteEdges {e | e ∈ L.map Subtype.val} := lift_delete sub L

theorem reduce_seed_indexed (hc : G.Connected) (ca : A.Connected) (o : A.verts)
    (ms : M ≤ G) (m : Matching M) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (I : SimpleGraph A.verts) (isub : I ≤ A.coe)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (peak : Peak A.coe I (w ∘ embedEdge A))
    {N η α b₀ δ : ℝ} {g k : ℕ} {B : G.Subgraph}
    {γ β ε : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hp : 0 < α) (hd : 0 < δ) (hs : δ < 1/10)
    (endA : Ended N η α b₀ w g k B A) (rank : graphNullity G < g)
    (outerPeak : Peak G M w)
    (data : ∀ n, n < 2*g →
      γ n < α ∧ b₀ ≤ β n ∧ 0 < β n ∧ β n < 1 ∧ size g (β n) ≤ k ∧
      a n = N^(-γ n) ∧ b n = N^(β n) ∧ a n ≤ b n ∧
      (∀ e ∈ M.edgeSet, N^(β n) < w e) ∧
      (∀ H : G.Subgraph, H.Connected → H.coe.IsAcyclic → H.edgeSet.ncard ≤ ⌈2/β n⌉₊+1 →
        ∏ e ∈ edges H, w e ≤ N^(1+δ)) ∧
      ¬ Test (· < ·) G q w (size g (β n)) (a n) (b n) (ε n))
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
      restoreBridges G L ⊓ A.spanningCoe = T ∧
      let U := G.deleteEdges {e | e ∈ L}
      (∀ e ∈ X, Indexed G U w q a b ε 0 j e) ∧
      ∃ S Q W H, firstPrune D R o.val S Q ∧
        Journal D R (some (R.connectedComponentMk o.val)) (priority R w) a b 0 S X j W H ∧
        ∀ inner, Assignment (A.spanningCoe.deleteEdges {e | e ∈ Z}) inner →
        ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ e, ∀ x ∈ A.verts,
            ((A.spanningCoe.deleteEdges {f | f ∈ Z}).deleteEdges {e}).Reachable (inner x) x →
            (U.deleteEdges {e}).Reachable (z x) x := by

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
  have lim : j < 2*g := by
    change X.length ≤ 2*graphNullity D at bx
    change graphNullity D + graphNullity A.spanningCoe = graphNullity G at ranks
    omega
  let U := G.deleteEdges {e | e ∈ X++Z}
  have ix : ∀ e ∈ X, Indexed G U w q a b ε 0 j e := by
    obtain ⟨L,eql,_⟩ := journal s
    have ep : ∀ u v, u ∉ A.verts → R.Adj u v →
        ∀ t, D.Adj v t → s(v,t) ≠ s(u,v) → w s(v,t) < w s(u,v) := by
      intro u v n a t b
      exact outerPeak u v (a.resolve_left (fun d => n (A.edge_vert (restoreBridges_le _ _ d)))) t (h.1 b)
    apply outer_indexed (γ:=γ) (β:=β) h hn hp hd hs endA rank ep s
      (remaining L) _ U
    · intro e mem n
      rw [remaining_eq h.2.1,← eql,edgeSet_deleteEdges] at mem
      unfold U
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono h.1 mem.1,fun r => (List.mem_append.mp r).elim mem.2
        (fun y => n (ins e y))⟩
    · intro i _ ij
      obtain ⟨u,v,bp,bu,cap,wa,wb,ab,fu,tr,safe⟩ := data i (ij.trans lim)
      refine ⟨u,v,bp,bu,cap,wa,wb,ab,?_,tr,safe⟩
      intro e he n
      rw [edgeSet_sup] at he
      exact fu _ (he.resolve_left (fun d => n (edgeSet_mono (restoreBridges_le _ _) d)))
    · intro e _ n
      rw [eql,List.mem_map_of_injective Subtype.val_injective] at n
      simp [remaining,n]
  obtain ⟨W,H,log,orientation⟩ := splice_orientation ca o X Z P (priority R w) a b j
    (fun e m => (ext e m).1) ins pac (embed_acyclic A Y ac) acy
    (by rw [← id]; exact inf_le_left) R h S Q pq s
  refine ⟨X,Y,P,j,by simpa using endj,pat,pac,⟨S,Q,pq,s⟩,fun e m => (ext e m).1,
    List.nodup_append.mpr ⟨dx,nd.map (embed_inj A),?_⟩,?_,?_,?_,acy,t,id,ix,⟨S,Q,W,H,pq,log,orientation⟩⟩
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




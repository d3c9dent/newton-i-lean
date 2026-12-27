import CoulombR3.Section2.ReduceTwoStage
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
def embedEdge (A : G.Subgraph) := Sym2.map (Subtype.val : A.verts → V)

lemma embed_inj (A : G.Subgraph) : Function.Injective (embedEdge A) :=
  Sym2.map.injective Subtype.val_injective

lemma embed_list (A : G.Subgraph) (Y : List (Sym2 A.verts)) (u v : A.verts) :
    s(u.val,v.val) ∈ Y.map (embedEdge A) ↔ s(u,v) ∈ Y :=
  by
    change embedEdge A s(u,v) ∈ Y.map (embedEdge A) ↔ _
    exact List.mem_map_of_injective (embed_inj A)

lemma embed_acyclic (A : G.Subgraph) (Y : List (Sym2 A.verts))
    (ac : (A.coe.deleteEdges {e | e ∈ Y}).IsAcyclic) :
    (A.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge A)}).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v h
  have a : A.Adj u v := (deleteEdges_adj.mp h).1
  let x : A.verts := ⟨u,A.edge_vert a⟩
  let y : A.verts := ⟨v,A.edge_vert a.symm⟩
  have b : (A.coe.deleteEdges {e | e ∈ Y}).Adj x y :=
    deleteEdges_adj.mpr ⟨a,fun p => (deleteEdges_adj.mp h).2 ((embed_list A Y x y).mpr p)⟩
  apply isBridge_iff.mpr
  intro reach
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac b)
  obtain ⟨p⟩ := reach
  let H := (A.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge A)}).deleteEdges {s(u,v)}
  let K := (A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {s(x,y)}
  have go {i j} (q : H.Walk i j) (hi : i ∈ A.verts) (hj : j ∈ A.verts) :
      K.Reachable ⟨i,hi⟩ ⟨j,hj⟩ := by
    induction q with
    | nil => exact .rfl
    | @cons i k j h t ih =>
      unfold H at h
      rw [deleteEdges_adj,deleteEdges_adj] at h
      have m : A.Adj i k := h.1.1
      let z : A.verts := ⟨k,A.edge_vert m.symm⟩
      let w : A.verts := ⟨i,hi⟩
      have wk : K.Adj w z := by
        unfold K; rw [deleteEdges_adj,deleteEdges_adj]
        exact ⟨⟨m,fun h' => h.1.2 ((embed_list A Y w z).mpr h')⟩,
          fun h' => h.2 (congrArg (embedEdge A) (show s(w,z) = s(x,y) from h'))⟩
      exact wk.reachable.trans (ih z.property hj)
  exact go p x.property y.property

lemma embed_rank (c : A.Connected) : graphNullity A.coe ≤ graphNullity A.spanningCoe := by
  obtain ⟨u,hu⟩ := c.nonempty
  let Z := insert u (Set.toFinite A.vertsᶜ).toFinset
  have inj : Set.InjOn A.spanningCoe.connectedComponentMk (↑Z : Set V) := by
    intro x hx y hy eq
    have iso {i j : V} (p : A.spanningCoe.Reachable i j) (hi : i ∉ A.verts) : i = j := by
      obtain ⟨q⟩ := p
      cases q with
      | nil => rfl
      | cons a _ => exact False.elim (hi (A.edge_vert a))
    have p := ConnectedComponent.exact eq
    simp [Z] at hx hy
    rcases hx with h|h
    · rcases hy with h'|h'
      · exact h.trans h'.symm
      exact (iso p.symm h').symm
    exact iso p h
  have n := Finset.card_le_univ (Z.image A.spanningCoe.connectedComponentMk)
  rw [Finset.card_image_of_injOn inj,Fintype.card_eq_nat_card] at n
  unfold Z at n
  rw [Finset.card_insert_of_notMem (by simpa using hu),← Set.ncard_eq_toFinset_card] at n
  have s := Set.ncard_add_ncard_compl A.verts
  unfold graphNullity
  rw [card_connectedComponent_eq_one_iff.mpr c.coe,coe_edgeSet_ncard,Nat.card_coe_set_eq,
    Subgraph.edgeSet_spanningCoe]
  omega

open Sync
variable {H M : SimpleGraph V}
def Internal (H M : SimpleGraph V) (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (p : Option (Sym2 V)) (Y : List (Sym2 V)) :=
  match p with
  | some e => ∃ L, Y = e::L ∧ Output (H.deleteEdges {e}) M w none a b i L ∧
      e ∉ (restoreBridges H Y).edgeSet
  | none => if graphNullity H = 1 then
      ∃ e ∈ cyclic H, Y = [e] ∧ ∀ f ∈ cyclic H, w e ≤ w f
    else Output H M w none a b i Y

theorem internal_run (c : H.Connected) (sub : M ≤ H) (w : Sym2 V → ℝ)
    (peak : Peak H M w) (a b : ℕ → ℝ) (i : ℕ) (p : Option (Sym2 V))
    (pr : ∀ e, p = some e → e ∈ cyclic H ∧ e ∉ M.edgeSet) :
    ∃ Y, Internal H M w a b i p Y ∧ Y.Nodup ∧
      (∀ e ∈ Y, e ∈ H.edgeSet ∧ e ∉ M.edgeSet) ∧
      (H.deleteEdges {e | e ∈ Y}).IsAcyclic ∧ Y.length ≤ 2*graphNullity H := by
  cases p with
  | some e =>
    obtain ⟨cyc,no⟩ := pr e rfl
    obtain ⟨L,r,n,k,_,ac,_,miss⟩ := prescribed_run c sub w peak none a b i cyc no
    refine ⟨e::L,⟨L,rfl,r,miss⟩,n,?_,ac,k.le⟩
    intro f h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cyc).1,no⟩
    have z := output_mem r f h
    exact ⟨edgeSet_mono (deleteEdges_le _) z.1,z.2⟩
  | none =>
    by_cases rank : graphNullity H = 1
    · let F := (Set.toFinite M.edgeSet).toFinset
      obtain ⟨e,cyc,no,minimal,t,_,_⟩ := rank_one c rank w F
        (fun u v h _ => peak u v ((Set.Finite.mem_toFinset _).mp h))
      refine ⟨[e],?_,by simp,?_,?_,by simp [rank]⟩
      · simp only [Internal,if_pos rank]
        exact ⟨e,cyc,rfl,minimal⟩
      · intro f hf
        obtain rfl := List.mem_singleton.mp hf
        exact ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cyc).1,
          fun he => no ((Set.Finite.mem_toFinset _).mpr he)⟩
      · simpa using t.isAcyclic
    obtain ⟨Y,r,n,k,_,ac,_⟩ := construct c sub w peak none a b i
    exact ⟨Y,by simpa [Internal,rank] using r,n,output_mem r,ac,k⟩


theorem assembled (hc : G.Connected) (ca : A.Connected) (o : A.verts)
    (ms : M ≤ G) (m : Matching M) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (I : SimpleGraph A.verts) (isub : I ≤ A.coe)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (peak : Peak A.coe I (w ∘ embedEdge A))
    (p : Option (Sym2 A.verts))
    (pr : ∀ e, p = some e → e ∈ cyclic A.coe ∧ e ∉ I.edgeSet) :
    ∃ X Y, Internal A.coe I (w ∘ embedEdge A) a b (2*graphNullity G) p Y ∧
      let Z := Y.map (embedEdge A)
      let T := restoreBridges A.spanningCoe Z
      let D := G.deleteEdges (A.spanningCoe.edgeSet \ T.edgeSet)
      let L := X ++ Z
      Output D (T ⊔ M) (priority (T ⊔ M) w) (some o.val) a b 0 X ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ L.Nodup ∧ L.length ≤ 2*graphNullity G ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧
      (∀ e ∈ I.edgeSet, embedEdge A e ∈ (G.deleteEdges {e | e ∈ L}).edgeSet) ∧
      (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧ (restoreBridges G L).IsTree ∧
      restoreBridges G L ⊓ A.spanningCoe = T := by
  obtain ⟨Y,pat,nd,mem,ac,sz⟩ := internal_run ca.coe isub (w ∘ embedEdge A)
    peak a b (2*graphNullity G) p pr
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
  obtain ⟨X,out,ext,nod,cnt,keep,acy,t,_,ident⟩ := two_stage hc A.spanningCoe_le ms m
    (fun x y z h m => sep x y h (A.edge_vert m)) Z (nd.map (embed_inj A)) ins
    (embed_acyclic A Y ac) len w o.val a b
  refine ⟨X,Y,pat,out,ext,nod,cnt,keep,?_,acy,t,ident⟩
  intro e he
  have u := edgeSet_mono isub he
  rw [Subgraph.edgeSet_coe] at u
  have memA : embedEdge A e ∈ A.spanningCoe.edgeSet := u
  rw [edgeSet_deleteEdges]
  refine ⟨A.edgeSet_subset u,?_⟩
  intro h
  rcases List.mem_append.mp h with x|y
  · exact ext _ x memA
  exact (mem e ((List.mem_map_of_injective (embed_inj A)).mp y)).2 he

end Blocks

end
end CoulombR3.Section2.Reduction





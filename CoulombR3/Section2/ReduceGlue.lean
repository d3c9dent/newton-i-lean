import CoulombR3.Section2.ReduceOrder
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {H D A : SimpleGraph V}

lemma restore_join (sub : D ≤ H) (ae : A ≤ H) (cover : H ≤ D ⊔ A)
    (X Y : List (Sym2 V)) (outside : ∀ e ∈ X, e ∈ D.edgeSet ∧ e ∉ A.edgeSet)
    (inside : ∀ e ∈ Y, e ∈ A.edgeSet) (distinct : X.Nodup) (dy : Y.Nodup) :
    restoreBridges H (X++Y) ≤ restoreBridges D X ⊔ restoreBridges A Y := by
  induction X generalizing H D with
  | nil =>
    simp only [List.nil_append,restoreBridges]
    clear outside sub
    induction Y generalizing H A with
    | nil => exact cover
    | cons e L ih =>
      obtain ⟨repeated,dh⟩ := List.nodup_cons.mp dy
      have h := ih (H:=H.deleteEdges {e}) (A:=A.deleteEdges {e})
        (by
          intro f hf
          rw [edgeSet_deleteEdges]
          exact ⟨inside f (List.mem_cons_of_mem _ hf),fun eq => repeated (by rwa [← (show f=e from eq)])⟩)
        dh
        (deleteEdges_mono ae) (by
          intro x y a
          rw [deleteEdges_adj] at a
          rcases cover a.1 with d|m
          · exact Or.inl d
          exact Or.inr (deleteEdges_adj.mpr ⟨m,a.2⟩))
      rw [restoreBridges,restoreBridges]
      split_ifs with p q q
      · exact sup_le (h.trans (sup_le_sup_left le_sup_left _)) (le_sup_right.trans le_sup_right)
      · exact False.elim (q ⟨inside e List.mem_cons_self,p.2.anti ae⟩)
      · exact h.trans (sup_le_sup_left le_sup_left _)
      · exact h
  | cons e L ih =>
    rw [List.nodup_cons] at distinct
    have h := ih (H:=H.deleteEdges {e}) (D:=D.deleteEdges {e}) (deleteEdges_mono sub)
      (by
        intro x y a
        rw [deleteEdges_adj]
        exact ⟨ae a,fun eq => (outside e List.mem_cons_self).2 (by rw [← (show s(x,y)=e from eq)]; exact a)⟩)
      (by
        intro x y a
        rw [deleteEdges_adj] at a
        rcases cover a.1 with d|m
        · exact Or.inl (deleteEdges_adj.mpr ⟨d,a.2⟩)
        exact Or.inr m)
      (by
        intro f hf
        rw [edgeSet_deleteEdges]
        exact ⟨⟨(outside f (List.mem_cons_of_mem _ hf)).1,fun eq =>
          distinct.1 (by rwa [← (show f=e from eq)])⟩,(outside f (List.mem_cons_of_mem _ hf)).2⟩)
      distinct.2
    rw [List.cons_append,restoreBridges,restoreBridges]
    split_ifs with p q q
    · exact sup_le (h.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left)
    · exact False.elim (q ⟨(outside e List.mem_cons_self).1,p.2.anti sub⟩)
    · exact h.trans (sup_le_sup_right le_sup_left _)
    · exact h

theorem glue (hc : H.Connected) (sub : D ≤ H) (ae : A ≤ H) (cover : H ≤ D ⊔ A)
    (X Y : List (Sym2 V)) (outside : ∀ e ∈ X, e ∈ D.edgeSet ∧ e ∉ A.edgeSet)
    (inside : ∀ e ∈ Y, e ∈ A.edgeSet) (dx : X.Nodup) (dy : Y.Nodup)
    (pr : restoreBridges A Y ≤ restoreBridges D X)
    (t : (restoreBridges D X).IsTree)
    (ac : (D.deleteEdges {e | e ∈ X}).IsAcyclic)
    (retain : A.deleteEdges {e | e ∈ Y} ≤ D) :
    (H.deleteEdges {e | e ∈ X++Y}).IsAcyclic ∧
      restoreBridges H (X++Y) = restoreBridges D X := by
  have f : (H.deleteEdges {e | e ∈ X++Y}).IsAcyclic := by
    apply ac.anti
    intro u v a
    simp only [deleteEdges_adj,Set.mem_ofPred_eq,List.mem_append,not_or] at a ⊢
    refine ⟨?_,a.2.1⟩
    rcases cover a.1 with d|m
    · exact d
    exact retain (deleteEdges_adj.mpr ⟨m,a.2.2⟩)
  have le := (restore_join sub ae cover X Y outside inside dx dy).trans (sup_le le_rfl pr)
  exact ⟨f,le_antisymm le ((isTree_iff_minimal_connected.mp t).2
    (restoreBridges_isTree H hc _ f).connected le)⟩

local instance (priority := high) glueEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

theorem construct_protected {M : SimpleGraph V} (c : D.Connected) (sub : M ≤ D) (w : Sym2 V → ℝ) (peak : Protected D M w)
    (o : Option V) (a b : ℕ → ℝ) (i : ℕ) :
    ∃ L, Output D M w o a b i L ∧ L.Nodup ∧ L.length ≤ 2*graphNullity D ∧
      M ≤ D.deleteEdges {e | e ∈ L} ∧ (D.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges D L).IsTree := by
  obtain ⟨S,P,C,Q,K,T,p,run,tk,ch,nd,m,ac,pr,t⟩ := forest_protected c sub w peak
    (o.map M.connectedComponentMk) a b i
  let R := C ++ (K \ T).toList
  have eq := lift_delete sub R
  have h := total_bound c sub run tk ch nd (by rw [eq]; exact ac)
  refine ⟨R.map Subtype.val,⟨S,P,C,Q,K,T,p,run,tk,ch,rfl,?_⟩,
    nd.map Subtype.val_injective,by rw [List.length_map]; exact h,m,ac,t⟩
  obtain ⟨z,hz,hx,hv⟩ := orient o pr
  refine ⟨z,hz,hx,hv,?_,?_⟩
  · intro x; exact (hz.1 x).mono eq.le
  · intro x y r; exact propagate hz (r.mono eq.ge)


lemma survive (H : SimpleGraph V) (L : List (Sym2 V)) :
    H.deleteEdges {e | e ∈ L} ≤ restoreBridges H L := by
  induction L generalizing H with
  | nil => exact deleteEdges_le _
  | cons e L ih =>
    have eq : H.deleteEdges {x | x ∈ e::L} =
        (H.deleteEdges {e}).deleteEdges {x | x ∈ L} := by ext; simp
    rw [eq,restoreBridges]
    split
    · exact (ih _).trans le_sup_left
    exact ih _

lemma output_mem {M : SimpleGraph V} {w : Sym2 V → ℝ} {o a b i L}
    (out : Output H M w o a b i L) : ∀ e ∈ L, e ∈ H.edgeSet ∧ e ∉ M.edgeSet := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := out
  intro e he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  exact x.property

lemma remove_internal (hc : H.Connected) (ae : A ≤ H) (Y : List (Sym2 V))
    (ac : (A.deleteEdges {e | e ∈ Y}).IsAcyclic) :
    let T := restoreBridges A Y
    let D := H.deleteEdges (A.edgeSet \ T.edgeSet)
    D.Connected ∧ T ≤ D ∧ H ≤ D ⊔ A ∧ graphNullity D + graphNullity A = graphNullity H := by
  intro T D
  have ta : T ≤ A := restoreBridges_le .. 
  have td : T ≤ D := by
    intro x y h
    rw [deleteEdges_adj]
    exact ⟨ae (ta h),fun bad => bad.2 h⟩
  have cover : H ≤ D ⊔ A := by
    intro x y h
    by_cases m : A.Adj x y
    · exact .inr m
    exact Or.inl (deleteEdges_adj.mpr ⟨h,fun z => m z.1⟩)
  have tr := restoreBridges_isAcyclic_and_reachable A Y ac
  have dc : D.Connected := by
    have := hc.nonempty
    refine ⟨?_⟩
    intro x y
    obtain ⟨p⟩ := hc.preconnected x y
    induction p with
    | nil => exact .rfl
    | cons h _ ih =>
      rcases cover h with d|m
      · exact d.reachable.trans ih
      exact (((tr.2 _ _).mpr m.reachable).mono td).trans ih
  refine ⟨dc,td,cover,?_⟩
  have n := tr.1.ncard_edgeSet_add_card_connectedComponent
  have eq := card_connectedComponent_eq_of_reachable_iff (K₁:=T) (K₂:=A) tr.2
  have u := Sync.graph_count H
  have v := Sync.graph_count D
  have b := Sync.graph_count A
  change T.edgeSet.ncard + Nat.card T.ConnectedComponent = Nat.card V at n
  have s : A.edgeSet \ T.edgeSet ⊆ H.edgeSet := Set.diff_subset.trans (edgeSet_mono ae)
  have count : D.edgeSet.ncard = H.edgeSet.ncard - (A.edgeSet.ncard - T.edgeSet.ncard) := by
    unfold D
    rw [edgeSet_deleteEdges,Set.ncard_sdiff s,Set.ncard_sdiff (edgeSet_mono ta)]
  have l := Set.ncard_le_ncard (edgeSet_mono ta)
  have j := Set.ncard_le_ncard (edgeSet_mono ae)
  have r := card_connectedComponent_eq_one_iff.mpr dc
  have q := card_connectedComponent_eq_one_iff.mpr hc
  unfold graphNullity
  omega
end Blocks
end
end CoulombR3.Section2.Reduction



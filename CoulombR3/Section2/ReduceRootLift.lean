import CoulombR3.Section2.ReduceIndexed
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) rootLiveEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def Exterior (A : G.Subgraph) (D M : SimpleGraph V) (o : V) :=
  D ≤ G ∧ M ≤ D ∧ (∀ u, M.connectedComponentMk u = M.connectedComponentMk o ↔ u ∈ A.verts) ∧
  (∀ e : Live D M, e.val ∉ A.edgeSet) ∧
  (∀ x y, x ∉ A.verts → y ∉ A.verts → M.Reachable x y → x = y ∨ M.Adj x y) ∧
  (∀ x y z, x ∉ A.verts → M.Adj x y → M.Adj x z → y = z) ∧
  (∀ x y, M.Adj x y → x ∈ A.verts → A.Adj x y)

def asSub (sub : D ≤ G) (B : D.Subgraph) : G.Subgraph :=
  ⟨B.verts,B.Adj,fun h => sub (B.adj_sub h),B.edge_vert,B.symm⟩

variable {o : V}
def extension (h : Exterior A D M o) (K : Finset (Live D M)) (x : Live D M) :=
  A ⊔ asSub h.1 (liftedComponent h.2.1 K (ends x.val).1)

lemma root_counts (ca : A.Connected) (h : Exterior A D M o)
    (link : ∃ e ∈ K, ∀ f ∈ K, EdgeChain left right K e f)
    (root : M.connectedComponentMk o ∈ active K) (x : Live D M) (hx : x ∈ K) :
    let J := extension h K x
    J.Connected ∧ J.verts.ncard ≤ A.verts.ncard + 2*(active K).card ∧
      d A + K.card + 1 ≤ d J + (active K).card := by
  intro J
  let B := liftedComponent h.2.1 K (ends x.val).1
  let P := M.connectedComponentMk
  let r := P o
  have hv (u) : u ∈ B.verts ↔ P u ∈ active K := active_lift h.2.1 link hx u
  have cb : (asSub h.1 B).Connected :=
    ⟨((liftGraph K).connectedComponentMk (ends x.val).1).connected_toSubgraph.coe⟩
  have ha := h.2.2.1
  have cj : J.Connected := Subgraph.connected_sup ca.preconnected cb.preconnected
    ⟨o,(ha o).mp rfl,(hv o).mpr root⟩
  have jv : J.verts = B.verts := by
    ext u
    change u ∈ A.verts ∨ u ∈ B.verts ↔ _
    exact or_iff_right_of_imp fun m => (hv u).mpr (by
      change M.connectedComponentMk u ∈ _
      rw [(ha u).mpr m]; exact root)
  let Z := pick '' (↑((active K).erase r) : Set M.ConnectedComponent)
  have z : Z ⊆ B.verts \ A.verts := by
    rintro _ ⟨v,hv',rfl⟩
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hv'
    exact ⟨(hv _).mpr (by unfold P; rw [pick_eq]; exact m),
      fun a => n ((pick_eq v).symm.trans ((ha _).mpr a))⟩
  have nz : Z.ncard + 1 = (active K).card := by
    rw [Set.ncard_image_of_injective _ (show Function.Injective (pick (M:=M)) from
      Function.LeftInverse.injective pick_eq),Set.ncard_coe_finset]
    exact Finset.card_erase_add_one root
  let Y := (B.verts \ A.verts) \ Z
  have av : A.verts ⊆ B.verts := by rw [← jv]; exact fun _ a => Or.inl a
  have card := Set.ncard_sdiff_add_ncard_of_subset z
  change Y.ncard + Z.ncard = _ at card
  have sum := Set.ncard_sdiff_add_ncard_of_subset av
  have rep (u) (m : u ∈ Y) : pick (P u) ∈ Z :=
    ⟨P u,Finset.mem_erase.mpr ⟨fun e => m.1.2 ((ha u).mp e),(hv u).mp m.1.1⟩,rfl⟩
  have extra (u) (m : u ∈ Y) : M.Adj u (pick (P u)) := by
    rcases h.2.2.2.2.1 u _ m.1.2 (z (rep u m)).2
        (ConnectedComponent.exact (pick_eq (P u)).symm) with eq|a
    · exact False.elim (m.2 (eq.symm ▸ rep u m))
    exact a
  have small : Y.ncard ≤ (active K).card := by
    have inj : Set.InjOn P Y := by
      intro u hu v hv' eq
      have m := (extra u hu).symm
      rw [eq] at m
      exact h.2.2.2.2.2.1 _ _ _ (z (rep v hv')).2 m (extra v hv').symm
    rw [← Set.ncard_coe_finset,← inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun u m => (hv u).mp m.1.1)
  let g (u : V) := s(u,pick (P u))
  have inj : Set.InjOn g Y := by
    intro u hu v hv' eq
    rcases Sym2.eq_iff.mp eq with a|a
    · exact a.1
    exact False.elim (hu.2 (a.1.symm ▸ rep v hv'))
  let F := (fun e : Live D M => e.val) '' (↑K : Set (Live D M))
  have le : F ∪ g '' Y ⊆ J.edgeSet \ A.edgeSet := by
    rintro _ (⟨e,m,rfl⟩|⟨u,hu,rfl⟩)
    · refine ⟨?_,h.2.2.2.1 e⟩
      change e.val ∈ J.edgeSet
      rw [← ends_eq e.val]
      exact Or.inr (show B.Adj (ends e.val).1 (ends e.val).2 from
        ⟨active_color link hx (al ⟨e,m⟩),active_color link hx (ar ⟨e,m⟩),lift_adj m (ends_eq _)⟩)
    exact ⟨Or.inr (show B.Adj u (pick (P u)) from
      ⟨hu.1.1,(z (rep u hu)).1,Or.inl (extra u hu)⟩),fun a => hu.1.2 (A.edge_vert a)⟩
  have dis : Disjoint F (g '' Y) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e,_,rfl⟩ ⟨u,hu,eq⟩
    change g u = e.val at eq
    exact e.property.2 (eq ▸ (show g u ∈ M.edgeSet from extra u hu))
  have n := Set.ncard_le_ncard le
  unfold F at n dis
  rw [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset,inj.ncard_image] at n
  have add := Set.ncard_sdiff_add_ncard_of_subset (Subgraph.edgeSet_mono (show A ≤ J from le_sup_left))
  have base := ca.coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at base
  refine ⟨cj,?_⟩
  unfold d
  rw [jv]
  omega
theorem restored_exterior (ca : A.Connected) (o : A.verts)
    (ms : M ≤ G) (mt : Matching M) (sep : ∀ x y, M.Adj x y → x ∉ A.verts)
    (Z : List (Sym2 V)) (ac : (A.spanningCoe.deleteEdges {e | e ∈ Z}).IsAcyclic) :
    let T := restoreBridges A.spanningCoe Z
    let D := G.deleteEdges (A.spanningCoe.edgeSet \ T.edgeSet)
    Exterior A D (T ⊔ M) o.val := by
  intro T D
  have ta : T ≤ A.spanningCoe := restoreBridges_le ..
  have off {x y} (n : x ∉ A.verts) (h : (T ⊔ M).Adj x y) : M.Adj x y :=
    h.resolve_left (fun b => n (A.edge_vert (ta b)))
  have outside {x y} (r : (T ⊔ M).Reachable x y) (n : x ∉ A.verts) :
      M.Reachable x y ∧ y ∉ A.verts := by
    obtain ⟨p⟩ := r
    induction p with
    | nil => exact ⟨.rfl,n⟩
    | cons a _ ih =>
      have m := off n a
      obtain ⟨b,c⟩ := ih (sep _ _ m.symm)
      exact ⟨m.reachable.trans b,c⟩
  refine ⟨deleteEdges_le _,?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    rw [deleteEdges_adj]
    rcases h with t|m
    · exact ⟨A.adj_sub (ta t),fun z => z.2 t⟩
    exact ⟨ms m,fun z => sep x y m (A.edge_vert z.1)⟩
  · intro u
    constructor
    · intro h
      exact Classical.byContradiction fun n =>
        (outside (ConnectedComponent.exact h) n).2 o.property
    intro m
    have r : A.spanningCoe.Reachable u o.val :=
      (ca.coe.preconnected ⟨u,m⟩ o).map (⟨Subtype.val,fun h => h⟩ : A.coe →g A.spanningCoe)
    exact ConnectedComponent.sound ((((restoreBridges_isAcyclic_and_reachable
      A.spanningCoe Z ac).2 _ _).mpr r).mono (show T ≤ T ⊔ M from le_sup_left))
  · intro e he
    have a := (Set.ext_iff.mp (G.edgeSet_deleteEdges (A.spanningCoe.edgeSet \ T.edgeSet)) e.val).mp e.property.1
    exact a.2 ⟨he,fun t => e.property.2 (edgeSet_mono (show T ≤ T ⊔ M from le_sup_left) t)⟩
  · exact fun _ _ n _ r => (pair_reach mt (outside r n).1).imp_right Or.inr
  · exact fun _ _ _ n a b => mt _ _ _ (off n a) (off n b)
  · exact fun x y h m => ta (h.resolve_right (fun b => sep x y b m))

end Blocks
end
end CoulombR3.Section2.Reduction




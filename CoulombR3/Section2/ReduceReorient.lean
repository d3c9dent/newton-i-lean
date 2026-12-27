import CoulombR3.Section2.ReduceJournal
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) reorientEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma trim_path (A : G.Subgraph) (P : List (Sym2 V))
    (ac : (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic)
    (X : Set (Sym2 V)) (out : ∀ e ∈ X, e ∉ A.edgeSet) (H : SimpleGraph V) (sub : H ≤ G)
    {x y} (p : (H.deleteEdges X).Reachable x y) :
    ((trim G A.spanningCoe P).deleteEdges X).Reachable x y := by
  have le : restoreBridges A.spanningCoe P ≤ (trim G A.spanningCoe P).deleteEdges X := by
    intro u v a
    have t := restoreBridges_le A.spanningCoe P a
    rw [deleteEdges_adj,trim,deleteEdges_adj]
    exact ⟨⟨A.adj_sub t,fun n => n.2 a⟩,fun n => out _ n t⟩
  obtain ⟨q⟩ := p
  induction q with
  | nil => exact .rfl
  | @cons i j k a t ih =>
    refine Reachable.trans ?_ ih
    rw [deleteEdges_adj] at a
    by_cases m : A.Adj i j
    · exact (((restoreBridges_isAcyclic_and_reachable _ _ ac).2 i j).mpr
        (show A.spanningCoe.Adj i j from m).reachable).mono le
    apply Adj.reachable
    rw [deleteEdges_adj,trim,deleteEdges_adj]
    exact ⟨⟨sub a.1,fun n => m n.1⟩,a.2⟩

theorem reorient (ca : A.Connected) (o : A.verts) (X Y P : List (Sym2 V))
    (outside : ∀ e ∈ X, e ∉ A.edgeSet) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (refac : (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic)
    (internal : (A.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (ac : (G.deleteEdges {e | e ∈ X++Y}).IsAcyclic)
    (keep : restoreBridges A.spanningCoe Y ≤ restoreBridges G (X++Y)) :
    let F := (trim G A.spanningCoe P).deleteEdges {e | e ∈ X}
    let U := G.deleteEdges {e | e ∈ X++Y}
    let I := A.spanningCoe.deleteEdges {e | e ∈ Y}
    ∀ outer inner, Assignment F outer → outer o.val = o.val → Assignment I inner →
      ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
        (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
        (∀ e ∉ A.edgeSet, ∀ x, (F.deleteEdges {e}).Reachable (outer x) x →
          (U.deleteEdges {e}).Reachable (z x) x) ∧
        ∀ e, ∀ x ∈ A.verts, (I.deleteEdges {e}).Reachable (inner x) x →
          (U.deleteEdges {e}).Reachable (z x) x := by
  intro F U I outer inner ho fix hi
  let B := (trim G A.spanningCoe Y).deleteEdges {e | e ∈ X}
  have hb : Assignment B outer :=
    ⟨fun x => trim_path A Y internal _ outside _ (deleteEdges_le _) (ho.1 x),
      fun x y h => ho.2 x y (trim_path A P refac _ outside _ (deleteEdges_le _) h)⟩
  have seed (x) (hx : x ∈ A.verts) : outer x ∈ A.verts := by
    have le : A.spanningCoe ≤ G.deleteEdges {e | e ∈ X} := by
      intro i j a
      exact (deleteEdges_adj ..).mpr ⟨A.adj_sub a,fun n => outside _ n a⟩
    have r : A.spanningCoe.Reachable x o.val :=
      (ca.coe.preconnected ⟨x,hx⟩ o).map (⟨Subtype.val,fun h => h⟩ : A.coe →g A.spanningCoe)
    rw [ho.2 x o.val (trim_path A P refac _ outside G le_rfl (r.mono le)),fix]
    exact o.property
  obtain ⟨z,u,v,r,t,y⟩ := seed_orientation ca X Y outside inside internal ac keep outer inner hb seed hi
  refine ⟨z,u,v,r,?_,y⟩
  intro e n x h
  apply t e n x
  have join (H : SimpleGraph V) : (H.deleteEdges {e | e ∈ X}).deleteEdges {e} =
      H.deleteEdges (insert e {e | e ∈ X}) := by ext; simp
  unfold F at h
  rw [join] at h ⊢
  exact trim_path A Y internal _ (by
    intro f m
    rcases m with rfl|m
    · exact n
    exact outside _ m) _ (deleteEdges_le _) h
theorem splice_orientation (ca : A.Connected) (o : A.verts)
    (X Y P : List (Sym2 V)) (w : Sym2 V → ℝ) (a b : ℕ → ℝ) (j : ℕ)
    (outside : ∀ e ∈ X, e ∉ A.edgeSet) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (refac : (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic)
    (internal : (A.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (ac : (G.deleteEdges {e | e ∈ X++Y}).IsAcyclic)
    (keep : restoreBridges A.spanningCoe Y ≤ restoreBridges G (X++Y)) :
    let U := G.deleteEdges {e | e ∈ X++Y}
    let I := A.spanningCoe.deleteEdges {e | e ∈ Y}
    let D := trim G A.spanningCoe P
    ∀ (R : SimpleGraph V), Exterior A D R o.val →
    ∀ S Q, firstPrune D R o.val S Q →
      Schedule D R (some (R.connectedComponentMk o.val)) w a b 0 S X j →
      ∃ W H, Journal D R (some (R.connectedComponentMk o.val)) w a b 0 S X j W H ∧
        ∀ inner, Assignment I inner →
        ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
          (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
          (∀ v e, (v,e) ∈ Q++W → e.val ∈ U.edgeSet ∧
            ∃ x y, s(x,y) = e.val ∧ R.connectedComponentMk y = v ∧
              (U.deleteEdges {e.val}).Reachable (z y) x) ∧
          ∀ e, ∀ x ∈ A.verts, (I.deleteEdges {e}).Reachable (inner x) x →
            (U.deleteEdges {e}).Reachable (z x) x := by
  intro U I D R ext S Q p s
  obtain ⟨W,H,h,outer,ho,fix,en⟩ := orient_schedule ext.2.1 (some o.val) p s
  refine ⟨W,H,h,?_⟩
  intro inner hi
  obtain ⟨z,hz,eq,seed,off,onA⟩ := reorient ca o X Y P outside inside refac internal ac keep
    outer inner ho (fix _ rfl) hi
  refine ⟨z,hz,eq,seed,?_,onA⟩
  intro v e m
  obtain ⟨n,x,y,xy,vy,r⟩ := en v e m
  have out := ext.2.2.2.1 e
  refine ⟨?_,x,y,xy,vy,?_⟩
  · unfold U
    rw [edgeSet_deleteEdges]
    exact ⟨edgeSet_mono ext.1 e.property.1,fun a =>
      (List.mem_append.mp a).elim n (fun b => out (inside _ b))⟩
  have adj : (D.deleteEdges {e | e ∈ X}).Adj x y := by
    rw [← mem_edgeSet,xy,edgeSet_deleteEdges]
    exact ⟨e.property.1,n⟩
  rw [ho.2 y x adj.symm.reachable] at r
  rw [hz.2 y x (show U.Adj x y from by
    rw [← mem_edgeSet,xy,edgeSet_deleteEdges]
    exact ⟨edgeSet_mono ext.1 e.property.1,fun a =>
      (List.mem_append.mp a).elim n (fun b => out (inside _ b))⟩).symm.reachable]
  exact off _ out x r
end Blocks
end
end CoulombR3.Section2.Reduction



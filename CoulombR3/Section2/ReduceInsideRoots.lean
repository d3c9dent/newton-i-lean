import CoulombR3.Section2.ReduceConclusion
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) insideRootEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

def Directed (D M : SimpleGraph V) (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (Y : List (Sym2 V)) (z : V → V) :=
  ∃ S P W H j, Pruned (left (D:=D) (M:=M)) right none Finset.univ S P ∧
    Journal D M none w a b i S Y j W H ∧
    ∀ v e, (v,e) ∈ P++W → e.val ∉ Y ∧
      ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
        ((D.deleteEdges {e | e ∈ Y}).deleteEdges {e.val}).Reachable (z y) x

def DirectedInside (D M : SimpleGraph V) (w : Sym2 V → ℝ) (a b : ℕ → ℝ)
    (i : ℕ) (p : Option (Sym2 V)) (Y : List (Sym2 V)) (z : V → V) :=
  match p with
  | some e => ∃ L, Y = e::L ∧ Directed (D.deleteEdges {e}) M w a b i L z
  | none => Directed D M w a b i Y z ∨
      (graphNullity D = 1 ∧ ∃ e, Y = [e] ∧ b i < w e)

lemma direct_one (sub : M ≤ D) {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i Y}
    (h : Scheduled D M w none a b i Y) :
    ∃ z, Assignment (D.deleteEdges {e | e ∈ Y}) z ∧ Directed D M w a b i Y z := by
  obtain ⟨S,P,j,c,s,_⟩ := h
  obtain ⟨W,H,r,z,u,_,en⟩ := orient_schedule sub none c s
  exact ⟨z,u,S,P,W,H,j,c,r,en⟩

theorem direct_inside (c : D.Connected) (sub : M ≤ D) {w : Sym2 V → ℝ}
    (peak : Peak D M w) {a b : ℕ → ℝ} {i Y p}
    (free : ∀ e, p = some e → e ∉ M.edgeSet)
    (keep : ∀ e ∈ M.edgeSet, e ∉ Y)
    (h : ScheduledInternal D M w a b i p Y) :
    ∃ z, Assignment (D.deleteEdges {e | e ∈ Y}) z ∧ DirectedInside D M w a b i p Y z := by
  cases p with
  | some e =>
    obtain ⟨L,rfl,r,_⟩ := h
    have le : M ≤ D.deleteEdges {e} := by
      intro u v m
      rw [deleteEdges_adj]
      exact ⟨sub m,fun eq => free _ rfl ((show s(u,v) = e from eq) ▸
        (show s(u,v) ∈ M.edgeSet from m))⟩
    obtain ⟨z,ass,t⟩ := direct_one le r
    refine ⟨z,?_,L,rfl,t⟩
    rwa [show D.deleteEdges {f | f ∈ e::L} = (D.deleteEdges {e}).deleteEdges {f | f ∈ L}
      by ext; simp]
  | none =>
    by_cases r : graphNullity D = 1
    · simp only [ScheduledInternal,r,ite_true] at h
      obtain ⟨e,m,rfl,least⟩ := h
      let x : Live D M := ⟨e,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1,
        fun t => keep e t List.mem_cons_self⟩
      have tree : (D.deleteEdges {e}).IsTree := by
        obtain ⟨cc,d,_⟩ := prescribed c m []
        apply isTree_iff_connected_and_card.mpr
        refine ⟨cc,?_⟩
        have l := cc.card_vert_le_card_edgeSet_add_one
        rw [r] at d
        unfold graphNullity at d
        rw [card_connectedComponent_eq_one_iff.mpr cc] at d
        simp only [Nat.card_coe_set_eq] at d l ⊢
        omega
      have mt := peak_matching sub peak
      obtain ⟨P,K,p,c',hx,g⟩ := rank_one_rule sub mt r (x:=x) m tree least a b i
      rcases g with ⟨Q,run⟩|⟨ready,_⟩
      · have s : Schedule D M none w a b i K [e] (i+[x].length) := .stop run
        obtain ⟨W,H,l,z,u,_,en⟩ := orient_schedule sub none p s
        exact ⟨z,u,.inl ⟨K,P,W,H,_,p,l,en⟩⟩
      have ord := (rank_one_core sub mt r (x:=x) m tree p c').2.2 x hx
      obtain ⟨z,u,v,_⟩ := root_choice (D.deleteEdges {f | f ∈ [e]}) ∅
      exact ⟨z,⟨u,v⟩,.inr ⟨r,e,rfl,ready.2 x ord⟩⟩
    simp only [ScheduledInternal,r,ite_false] at h
    obtain ⟨z,u,v⟩ := direct_one sub h
    exact ⟨z,u,.inl v⟩

theorem expand_assignment (A : G.Subgraph) (Y : List (Sym2 A.verts)) (z : A.verts → A.verts)
    (h : Assignment (A.coe.deleteEdges {e | e ∈ Y}) z) :
    let U := A.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge A)}
    ∃ Z, Assignment U Z ∧ (∀ x : A.verts, Z x.val = (z x).val) ∧
      ∀ f x y, ((A.coe.deleteEdges {e | e ∈ Y}).deleteEdges {f}).Reachable (z y) x →
        (U.deleteEdges {embedEdge A f}).Reachable (Z y.val) x.val := by
  intro U
  let F := A.coe.deleteEdges {e | e ∈ Y}
  let Z (x : V) := if m : x ∈ A.verts then (z ⟨x,m⟩).val else x
  have eq (x : A.verts) : Z x.val = (z x).val := by simp [Z,x.property]
  let f : F →g U := ⟨Subtype.val,by
    intro x y a
    rw [deleteEdges_adj] at a ⊢
    exact ⟨a.1,fun m => a.2 ((embed_list A Y x y).mp m)⟩⟩
  refine ⟨Z,⟨?_,?_⟩,eq,?_⟩
  · intro x
    unfold Z
    split
    next m => exact (h.1 ⟨x,m⟩).map f
    exact .rfl
  · rintro x y ⟨p⟩
    induction p with
    | nil => rfl
    | @cons i j k a t ih =>
      rw [deleteEdges_adj] at a
      have u : A.Adj i j := a.1
      let x : A.verts := ⟨i,A.edge_vert u⟩
      let y : A.verts := ⟨j,A.edge_vert u.symm⟩
      have b : F.Adj x y := (deleteEdges_adj ..).mpr ⟨u,fun m => a.2 ((embed_list A Y x y).mpr m)⟩
      exact (eq x).trans ((congrArg Subtype.val (h.2 x y b.reachable)).trans ((eq y).symm.trans ih))
  intro e x y r
  rw [eq]
  let g : F.deleteEdges {e} →g U.deleteEdges {embedEdge A e} := ⟨Subtype.val,by
    intro u v a
    rw [deleteEdges_adj] at a ⊢
    exact ⟨f.map_rel' a.1,fun m => a.2 (embed_inj A m)⟩⟩
  exact r.map g
end Blocks
end
end CoulombR3.Section2.Reduction



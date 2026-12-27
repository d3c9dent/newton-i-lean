import CoulombR3.Section2.ReduceFinish
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) rootEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

def Rooted (S : Finset (Live D M)) (z : M.ConnectedComponent → V) :=
  (∀ x, (liftGraph S).Reachable x (z (M.connectedComponentMk x))) ∧
  (∀ e ∈ S, z (left e) = z (right e))

def Enters (S : Finset (Live D M)) (z : M.ConnectedComponent → V) (v : M.ConnectedComponent)
    (e : Live D M) :=
  ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
    ((liftGraph S).deleteEdges {e.val}).Reachable (z v) x

lemma lift_adj {S : Finset (Live D M)} {x y : V} {e : Live D M}
    (h : e ∈ S) (eq : s(x,y) = e.val) : (liftGraph S).Adj x y := by
  rw [← mem_edgeSet,eq]; exact (lift_mem _ _).mpr h

lemma lift_erase (S : Finset (Live D M)) (e : Live D M) :
    liftGraph (S.erase e) ≤ (liftGraph S).deleteEdges {e.val} := by
  intro x y a
  rw [deleteEdges_adj]
  refine ⟨lift_mono (Finset.erase_subset ..) a,?_⟩
  intro m
  have h : s(x,y) = e.val := m
  exact Finset.notMem_erase _ _ ((lift_mem _ _).mp (h ▸ (show s(x,y) ∈ (liftGraph (S.erase e)).edgeSet from a)))

lemma propagate {S : Finset (Live D M)} {z : M.ConnectedComponent → V} (h : Rooted S z)
    {x y : V} (p : (liftGraph S).Reachable x y) :
    z (M.connectedComponentMk x) = z (M.connectedComponentMk y) := by
  obtain ⟨q⟩ := p
  induction q with
  | nil => rfl
  | @cons u v _ a _ ih =>
    refine Eq.trans ?_ ih
    rw [liftGraph,sup_adj,fromEdgeSet_adj] at a
    rcases a with m|⟨⟨e,he,eq⟩,_⟩
    · rw [ConnectedComponent.sound m.reachable]
    have r := h.2 e he
    unfold left right at r
    rcases Sym2.eq_iff.mp ((ends_eq e.val).trans eq) with ⟨l,t⟩|⟨l,t⟩
    · rwa [l,t] at r
    · rw [l,t] at r; exact r.symm

lemma base_root (S : Finset (Live D M)) (o : Option V) :
    ∃ z, Rooted S z ∧ ∀ x, o = some x → z (M.connectedComponentMk x) = x := by
  let H := liftGraph S
  have h (c : H.ConnectedComponent) : ∃ x ∈ c.supp, ∀ y ∈ c.supp, o = some y → x = y := by
    by_cases a : ∃ y ∈ c.supp, o = some y
    · obtain ⟨y,hy,eq⟩ := a
      exact ⟨y,hy,fun t _ ht => Option.some.inj (eq.symm.trans ht)⟩
    obtain ⟨x,hx⟩ := c.nonempty_supp
    exact ⟨x,hx,fun t ht eq => False.elim (a ⟨t,ht,eq⟩)⟩
  choose r hr spec using h
  let z := fun c : M.ConnectedComponent => r (H.connectedComponentMk c.nonempty_supp.choose)
  have eq (x : V) : z (M.connectedComponentMk x) = r (H.connectedComponentMk x) := by
    unfold z
    apply congrArg r
    apply ConnectedComponent.sound
    exact (ConnectedComponent.exact (show M.connectedComponentMk
      (M.connectedComponentMk x).nonempty_supp.choose = M.connectedComponentMk x from
      (M.connectedComponentMk x).nonempty_supp.choose_spec)).mono (show M ≤ H from le_sup_left)
  refine ⟨z,⟨fun x => ?_,fun e he => ?_⟩,fun x hx => ?_⟩
  · rw [eq]
    exact (H.connectedComponentMk x).reachable_of_mem_supp rfl (hr _)
  · unfold left right
    rw [eq,eq,ConnectedComponent.sound (lift_adj he (ends_eq e.val)).reachable]
  · rw [eq]; exact spec _ x rfl hx

theorem orient {S K : Finset (Live D M)} {L} (o : Option V)
    (p : Pruned left right (o.map M.connectedComponentMk) S K L) :
    ∃ z, Rooted S z ∧ (∀ x, o = some x → z (M.connectedComponentMk x) = x) ∧
      ∀ v e, (v,e) ∈ L → Enters S z v e := by
  induction p with
  | stop S =>
    obtain ⟨z,h,k⟩ := base_root S o
    exact ⟨z,h,k,by simp⟩
  | @step v e S K L h p ih =>
    obtain ⟨z,hz,keep,prev⟩ := ih
    have he := h.2.1
    obtain ⟨ne,free⟩ := leaf_free h
    have side : ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
        M.connectedComponentMk x ≠ v ∧
        ((left e = v ∧ right e = M.connectedComponentMk x) ∨
         (right e = v ∧ left e = M.connectedComponentMk x)) := by
      rcases h.2.2.1 with a|a
      · exact ⟨(ends e.val).2,(ends e.val).1,(Sym2.eq_swap).trans (ends_eq _),
          a,fun b => ne (a.trans b.symm),.inl ⟨a,rfl⟩⟩
      · exact ⟨(ends e.val).1,(ends e.val).2,ends_eq _,a,
          fun b => ne (b.trans a.symm),.inr ⟨a,rfl⟩⟩
    obtain ⟨x,y,eq,yv,xv,dir⟩ := side
    let Z := fun u => if u = v then z (M.connectedComponentMk x) else z u
    have sub : liftGraph (S.erase e) ≤ liftGraph S := lift_mono (Finset.erase_subset ..)
    refine ⟨Z,⟨?_,?_⟩,?_,?_⟩
    · intro i
      unfold Z
      split
      next a =>
        have m := ConnectedComponent.exact (a.trans yv.symm)
        exact (m.mono (show M ≤ liftGraph S from le_sup_left)).trans
          ((lift_adj he eq).symm.reachable.trans ((hz.1 x).mono sub))
      exact (hz.1 i).mono sub
    · intro f hf
      by_cases a : f = e
      · subst f; rcases dir with ⟨l,r⟩|⟨l,r⟩ <;> simp [Z,l,r,xv]
      have n := free f (Finset.mem_erase.mpr ⟨a,hf⟩)
      unfold touches at n
      push Not at n
      simpa [Z,n.1,n.2] using hz.2 f (Finset.mem_erase.mpr ⟨a,hf⟩)
    · intro i hi
      have nv : M.connectedComponentMk i ≠ v := by
        intro a
        apply h.1
        rw [hi,Option.map_some,a]
      simpa [Z,nv] using keep i hi
    · intro u f mem
      rcases List.mem_cons.mp mem with a|a
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
        refine ⟨x,y,eq,yv,?_⟩
        simp only [Z,ite_true]
        exact (hz.1 x).symm.mono (lift_erase _ _)
      have info := (prune_order p).2.2.2.2 _ _ a
      have nv : u ≠ v := by
        rintro rfl
        exact free f info.1 info.2.2.2.1
      obtain ⟨i,j,w,q,r⟩ := prev u f a
      refine ⟨i,j,w,q,?_⟩
      simp only [Z,if_neg nv]
      exact r.mono (by intro a b hab; rw [deleteEdges_adj] at hab ⊢; exact ⟨sub hab.1,hab.2⟩)
end Blocks

end
end CoulombR3.Section2.Reduction


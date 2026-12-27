import CoulombR3.Section2.ReduceSeedIndexed
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) anchorEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}
theorem orient_fixed {S K : Finset (Live D M)} {L} (o : Option V)
    (p : Pruned left right (o.map M.connectedComponentMk) S K L) :
    ∃ z, Rooted S z ∧ (∀ x, o = some x → z (M.connectedComponentMk x) = x) ∧
      (∀ v e, (v,e) ∈ L → Enters S z v e) ∧
      ∀ v, v ∉ L.map Prod.fst → v ∉ active K → M.connectedComponentMk (z v) = v := by
  induction p with
  | stop S =>
    obtain ⟨z,h,k⟩ := base_root S o
    refine ⟨z,h,k,by simp,?_⟩
    intro v _ n
    have eq := pick_eq v
    have go {u y} (p : (liftGraph S).Walk u y) (a : M.connectedComponentMk u = v) :
        M.connectedComponentMk y = v := by
      induction p with
      | nil => exact a
      | @cons i j k b p ih =>
        apply ih
        rw [liftGraph,sup_adj,fromEdgeSet_adj] at b
        rcases b with m|⟨⟨f,m,t⟩,_⟩
        · exact (ConnectedComponent.sound m.reachable).symm.trans a
        apply False.elim
        apply n
        apply active_iff.mpr
        refine ⟨f,m,?_⟩
        have := Sym2.eq_iff.mp ((ends_eq f.val).trans t)
        unfold touches left right
        grind
    have p := h.1 (pick v)
    rw [eq] at p
    exact go p.some eq
  | @step v e S K L h p ih =>
    obtain ⟨z,hz,keep,prev,rest⟩ := ih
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
    refine ⟨Z,⟨?_,?_⟩,?_,?_,?_⟩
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
    · intro u n off
      simp only [List.map_cons,List.mem_cons,not_or] at n
      simpa [Z,n.1] using rest u n.2 off

lemma anchor_prefix {o : Option M.ConnectedComponent} {S : Finset (Live D M)} {P}
    (p : Pruned left right o S K P) {v} (m : v ∈ active K) :
    v ∉ P.map Prod.fst := by
  intro h
  obtain ⟨⟨u,f⟩,a,b⟩ := List.mem_map.mp h
  change u = v at b
  subst u
  obtain ⟨g,t,x⟩ := active_iff.mp m
  exact (prune_order p).2.2.2.2 _ _ a |>.2.2.2.2 g t x

def Anchor (v : M.ConnectedComponent) (Q : List (M.ConnectedComponent × Live D M))
    (T : Finset (Live D M)) := v ∉ Q.map Prod.fst ∧ v ∉ active T

lemma anchor_after {o : Option M.ConnectedComponent} {S T : Finset (Live D M)} {P Q W}
    (p : Pruned left right o S K P) {v} (m : v ∈ active K)
    (free : v ∉ Q.map Prod.fst) {J : Finset (Live D M)}
    (post : Pruned left right o J T W) (off : v ∉ active J) :
    Anchor v (P++Q++W) T := by
  have n := anchor_prefix p m
  have nw : v ∉ W.map Prod.fst := by
    intro a
    obtain ⟨⟨u,f⟩,b,c⟩ := List.mem_map.mp a
    change u = v at c
    subst u
    have z := (prune_order post).2.2.2.2 v f b
    exact off (active_iff.mpr ⟨f,z.1,z.2.2.2.1⟩)
  refine ⟨by simp [n,free,nw],?_⟩
  intro a
  obtain ⟨f,h,t⟩ := active_iff.mp a
  exact off (active_iff.mpr ⟨f,(prune_order post).1 h,t⟩)

theorem shared_root {o : Option V} {S J T : Finset (Live D M)} {P W L}
    (p : Pruned left right (o.map M.connectedComponentMk) S K P)
    {e f : Live D M} (ne : left e ≠ right e)
    (l : Leaf left right (o.map M.connectedComponentMk) K (left e) f)
    (r : Leaf left right (o.map M.connectedComponentMk) K (right e) f)
    (q : Pruned left right (o.map M.connectedComponentMk) K J ((left e,f)::L))
    (w : Pruned left right (o.map M.connectedComponentMk) J T W) :
    ∃ z, Rooted S z ∧ (∀ x, o = some x → z (M.connectedComponentMk x) = x) ∧
      (∀ v g, (v,g) ∈ P++((left e,f)::L)++W → Enters S z v g) ∧
      Enters S z (left e) f ∧ M.connectedComponentMk (z (right e)) = right e := by
  have off (g) (h : g ∈ K) (n : g ≠ f) := (leaf_free r).2 g (Finset.mem_erase.mpr ⟨n,h⟩)
  have free : right e ∉ (((left e,f)::L).map Prod.fst) := by
    rw [List.map_cons,List.mem_cons]
    rintro (a|a)
    · exact ne a.symm
    obtain ⟨⟨v,g⟩,b,c⟩ := List.mem_map.mp a
    change v = right e at c
    subst v
    have m := (prune_order q).2.2.2.2 _ _ (List.mem_cons_of_mem _ b)
    have d := (prune_order q).2.2.2.1
    rw [List.map_cons,List.nodup_cons] at d
    exact off g m.1 (fun h => d.1 (List.mem_map.mpr ⟨_,b,h⟩)) m.2.2.2.1
  have no : right e ∉ active J := by
    intro a
    obtain ⟨g,b,t⟩ := active_iff.mp a
    have n := ((prune_order q).2.2.2.2 _ _ List.mem_cons_self).2.1
    exact off g ((prune_order q).1 b) (fun h => n (h ▸ b)) t
  have fixed := anchor_after p (active_iff.mpr ⟨f,r.2.1,r.2.2.1⟩) free w no
  obtain ⟨z,h,k,en,a⟩ := orient_fixed o (prune_chain (prune_chain p q) w)
  exact ⟨z,h,k,en,en _ _ (by simp),a _ fixed.1 fixed.2⟩
end Blocks
end
end CoulombR3.Section2.Reduction


import CoulombR3.Section2.ReduceGlue
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {H D A M : SimpleGraph V}
lemma disjoint_forest (ac : A.IsAcyclic) (m : Matching M)
    (sep : ∀ x y z, M.Adj x y → ¬ A.Adj x z) : (A ⊔ M).IsAcyclic := by
  intro u p cp
  have q (x y : V) (a : A.Adj x y) {v} (t : (A ⊔ M).Walk x v) :
      ∀ e ∈ t.edges, e ∈ A.edgeSet := by
    induction t generalizing y with
    | nil => simp
    | @cons i j k b t ih =>
      have ij : A.Adj i j := b.resolve_right (fun h => sep _ _ _ h a)
      intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact ij
      exact ih _ ij.symm _ h
  cases p with
  | nil => simp at cp
  | @cons x y z a t =>
    by_cases b : A.Adj u y
    · exact ac (Walk.transfer _ _ (q u y b (Walk.cons a t))) (cp.transfer _)
    have xy : M.Adj u y := a.resolve_left b
    have n := ((Walk.cons_isCycle_iff t a).mp cp).2
    cases t with
    | nil => exact a.ne rfl
    | cons d s =>
      have h := m _ _ _ xy.symm (d.resolve_left (sep _ _ _ xy.symm))
      exact n (by simp [← h,Sym2.eq_swap])

def priority (M : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) :=
  if e ∈ M.edgeSet then (∑ f : Sym2 V, |w f|) + 1 else w e

lemma priority_protected (D M : SimpleGraph V) (ac : M.IsAcyclic) (w : Sym2 V → ℝ) :
    Protected D M (priority M w) := by
  apply protected_priority ac
  intro e he f _ hf
  simp only [priority,if_pos he,if_neg hf]
  have le : |w f| ≤ ∑ i : Sym2 V, |w i| :=
    Finset.single_le_sum (f:=fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
  linarith [le_abs_self (w f)]

theorem two_stage (hc : H.Connected) (ae : A ≤ H)
    (ms : M ≤ H) (m : Matching M) (sep : ∀ x y z, M.Adj x y → ¬ A.Adj x z)
    (Y : List (Sym2 V)) (dy : Y.Nodup) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (ac : (A.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (bound : Y.length ≤ 2*graphNullity A)
    (w : Sym2 V → ℝ) (o : V) (a b : ℕ → ℝ) :
    let T := restoreBridges A Y
    let D := H.deleteEdges (A.edgeSet \ T.edgeSet)
    ∃ X, Output D (T ⊔ M) (priority (T ⊔ M) w) (some o) a b 0 X ∧
      (∀ e ∈ X, e ∉ A.edgeSet) ∧ (X++Y).Nodup ∧ (X++Y).length ≤ 2*graphNullity H ∧
      M ≤ H.deleteEdges {e | e ∈ X++Y} ∧
      (H.deleteEdges {e | e ∈ X++Y}).IsAcyclic ∧
      (restoreBridges H (X++Y)).IsTree ∧ T ≤ restoreBridges H (X++Y) ∧
      restoreBridges H (X++Y) ⊓ A = T := by
  intro T D
  obtain ⟨dc,td,cover,ranks⟩ := remove_internal hc ae Y ac
  have ta : T ≤ A := restoreBridges_le ..
  have md : M ≤ D := by
    intro u v h
    rw [deleteEdges_adj]
    exact ⟨ms h,fun bad => sep _ _ _ h bad.1⟩
  have prot := priority_protected D (T ⊔ M)
    (disjoint_forest (restoreBridges_isAcyclic_and_reachable A Y ac).1 m
      (fun x y z h t => sep x y z h (ta t))) w
  obtain ⟨X,h,dx,bx,keep,forest,tree⟩ :=
    construct_protected dc (sup_le td md) _ prot (some o) a b 0
  have outer (e) (he : e ∈ X) : e ∈ D.edgeSet ∧ e ∉ A.edgeSet := by
    obtain ⟨p,q⟩ := output_mem h e he
    refine ⟨p,fun z => q ?_⟩
    change e ∈ D.edgeSet at p
    unfold D at p
    rw [edgeSet_deleteEdges] at p
    exact edgeSet_mono (show T ≤ T ⊔ M from le_sup_left) (by
      by_contra no
      exact p.2 ⟨z,no⟩)
  have pres : T ≤ restoreBridges D X := le_sup_left.trans (keep.trans (survive D X))
  have incl : D ≤ H := deleteEdges_le _
  obtain ⟨acyc,eq⟩ := glue hc incl ae cover X Y outer inside dx dy pres tree forest
    ((survive A Y).trans td)
  refine ⟨X,h,fun e he => (outer e he).2,?_,?_,?_,acyc,by rw [eq]; exact tree,
    by rw [eq]; exact pres,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨dx,dy,?_⟩
    intro e he f hf ef
    subst f; exact (outer _ he).2 (inside _ hf)
  · rw [List.length_append]
    change X.length ≤ 2*graphNullity D at bx
    change graphNullity D + graphNullity A = graphNullity H at ranks
    omega
  · intro x y q
    rw [deleteEdges_adj]
    refine ⟨ms q,?_⟩
    intro hit
    rcases List.mem_append.mp hit with ex|ey
    · exact (output_mem h _ ex).2 (Or.inr q)
    exact sep _ _ _ q (inside _ ey)
  · rw [eq]
    refine le_antisymm ?_ (le_inf pres ta)
    intro u v hv
    have z := (restoreBridges_le D X) hv.1
    rw [deleteEdges_adj] at z
    by_contra no
    exact z.2 ⟨hv.2,no⟩
end Blocks

end
end CoulombR3.Section2.Reduction



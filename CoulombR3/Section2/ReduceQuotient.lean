import CoulombR3.Section2.ReduceAll
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}

abbrev Live (D M : SimpleGraph V) := ↥(D.edgeSet \ M.edgeSet)
lemma rep (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
  induction e using Sym2.inductionOn with
  | _ i j => exact ⟨(i,j),rfl⟩
def ends (e : Sym2 V) := (rep e).choose
lemma ends_eq (e : Sym2 V) : s((ends e).1,(ends e).2) = e := by
  unfold ends
  exact (rep e).choose_spec
def left (e : Live D M) := M.connectedComponentMk (ends e.val).1
def right (e : Live D M) := M.connectedComponentMk (ends e.val).2

lemma quotient_link (c : D.Connected) :
    Linked (left (D:=D) (M:=M)) right := by
  intro S ne closed
  let P (x : V) := M.connectedComponentMk x ∈ S
  have step {u v} (h : D.Adj u v) : P u ↔ P v := by
    by_cases m : M.Adj u v
    · unfold P; rw [ConnectedComponent.sound m.reachable]
    let e : Live D M := ⟨s(u,v),h,m⟩
    have eq : s((ends e.val).1,(ends e.val).2) = s(u,v) := ends_eq _
    have hh := closed e
    unfold left right at hh
    unfold P
    rcases Sym2.eq_iff.mp eq with ⟨x,y⟩|⟨x,y⟩
    · rwa [x,y] at hh
    · rw [x,y] at hh; exact hh.symm
  have prop {u v} (p : D.Walk u v) : P u ↔ P v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,hu⟩ := x.nonempty_supp
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨v,hv⟩ := y.nonempty_supp
  change M.connectedComponentMk u = x at hu
  change M.connectedComponentMk v = y at hv
  rw [← hv]
  exact (prop (c.preconnected u v).some).mp (by unfold P; rwa [hu])

lemma quotient_rank (c : D.Connected) (sub : M ≤ D) :
    Nat.card (Live D M) + 1 + graphNullity M =
      Nat.card M.ConnectedComponent + graphNullity D := by
  have mono : M.edgeSet ⊆ D.edgeSet := fun e => by
    induction e using Sym2.inductionOn with
    | _ i j => exact fun h => sub h
  have count : Nat.card (Live D M) = D.edgeSet.ncard - M.edgeSet.ncard :=
    Set.ncard_sdiff mono (Set.toFinite _)
  have le := Set.ncard_le_ncard mono
  have m := graph_count M
  have h := graph_count D
  have one : Nat.card D.ConnectedComponent = 1 := card_connectedComponent_eq_one_iff.mpr c
  unfold graphNullity
  omega

def Matching (M : SimpleGraph V) := ∀ u v w, M.Adj u v → M.Adj u w → v = w

lemma pair_reach (m : Matching M) {x y : V} (h : M.Reachable x y) : x = y ∨ M.Adj x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .inl rfl
  | cons a _ ih =>
    rcases ih with rfl|b
    · exact .inr a
    exact .inl (m _ _ _ a.symm b)

lemma loop_free (m : Matching M) (e : Live D M) : left e ≠ right e := by
  intro eq
  have h : D.Adj (ends e.val).1 (ends e.val).2 := by
    rw [← SimpleGraph.mem_edgeSet,ends_eq]; exact e.property.1
  rcases pair_reach m (ConnectedComponent.exact eq) with a|a
  · exact h.ne a
  apply e.property.2
  rw [← ends_eq e.val]
  exact a

lemma matching_acyclic (m : Matching M) : M.IsAcyclic := by
  intro x p h
  cases p with
  | nil => simp at h
  | @cons x y z a q =>
    have c := Walk.cons_isCycle_iff q a |>.mp h
    cases q with
    | nil => exact a.ne rfl
    | cons b p =>
      have eq := m _ _ _ a.symm b
      exact c.2 (by simp [← eq,Sym2.eq_swap])
end Blocks

end
end CoulombR3.Section2.Reduction



import CoulombR3.Section3.CoordinatesOptions
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync Coordinates.Range Reduction.Blocks

variable {H : Full n} {q : Branch H} {x y z : H.verts}

lemma extend_rows {X Y : Type} [Fintype X] [Fintype Y] (c : Fintype.card X = Fintype.card Y)
    {S : Set X} {f : X → Y} (h : InjOn f S) :
    ∃ e : X ≃ Y, ∀ x ∈ S, e x = f x := by
  obtain ⟨g,m⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t:=Finset.univ)
    (c.trans Finset.card_univ.symm) (fun _ _ => Finset.mem_univ _) h
  exact ⟨g.trans (⟨Subtype.val,fun y => ⟨y,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩ : ↥(Finset.univ : Finset Y) ≃ Y),m⟩

abbrev Ed (q : Branch H) := ↥q.tree.edgeSet
def firm (q : Branch H) (x y : H.verts) := y = x ∨ q.order.blank.parent y ≠ none
abbrev Fixed (q : Branch H) (x : H.verts) := Subtype (firm q x)
abbrev Extra (q : Branch H) (x : H.verts) := {v // ¬firm q x v}

/-- Pair every retained edge with its measurement row. The remaining
absolute rows correspond bijectively to restored bridges. -/
structure Rows (q : Branch H) (x : H.verts) where
  index : H.verts ≃ Option (Ed q)
  zero : index x = none
  start : q.order.blank.parent x = none
  link : ∀ v u, q.order.blank.parent v = some u →
    ∃ e : Ed q, index v = some e ∧ e.val = s(v,u)

open Coordinates.Tree

def partialRow (q : Branch H) (v : H.verts) : Option (Ed q) :=
  match q.order.blank.parent v with
  | none => none
  | some u => if h : s(v,u) ∈ q.tree.edgeSet then some ⟨s(v,u),h⟩ else none

theorem rows {w : Coordinates.Range} (p : q.order.Sound w)
    (sub : q.order.forest ≤ q.tree) (tr : q.tree.IsTree) (root : q.order.z x = x) :
    Nonempty (Rows q x) := by
  have l := p.blank
  have sz : Fintype.card H.verts = Fintype.card (Option (Ed q)) := by
    rw [Fintype.card_option,← tr.card_edgeFinset]
    simp [Ed,SimpleGraph.edgeFinset]
  have r := l.root_iff.mpr root
  have nj (v u) (a : q.order.blank.parent v = some u) :
      s(v,u) ∈ q.tree.edgeSet := sub (l.adj a).symm
  have inj : InjOn (partialRow q) {v | firm q x v} := by
    intro v hv z hz e
    unfold partialRow at e
    cases a : q.order.blank.parent v <;> cases b : q.order.blank.parent z
    · exact (hv.resolve_right (not_not.mpr a)).trans (hz.resolve_right (not_not.mpr b)).symm
    · simp [a,b,nj _ _ b] at e
    · simp [a,b,nj _ _ a] at e
    · simp only [a,b,nj _ _ a,nj _ _ b,↓reduceDIte,Option.some.injEq,Subtype.mk.injEq] at e
      rcases Sym2.eq_iff.mp e with ⟨m,_⟩|⟨rfl,rfl⟩
      · exact m
      exact ((l.ord _ _ a).not_ge (l.ord _ _ b).le).elim
  obtain ⟨e,a⟩ := extend_rows sz inj
  refine ⟨e,?_,r,?_⟩
  · rw [a x (Or.inl rfl),partialRow,r]
  intro v u h
  refine ⟨⟨_,nj v u h⟩,?_,rfl⟩
  simp only [a v (Or.inr (by simp [h])),partialRow,h,nj v u h,↓reduceDIte]

end
end CoulombR3.Section3.TreeVolume

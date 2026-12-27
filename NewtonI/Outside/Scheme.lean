import NewtonI.Outside.Rank
import NewtonI.Outside.Entering

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

structure Scheme (V : Type) where
  r : Rules V
  B : Set (Sym2 V)
  gain : ℝ≥0∞
  deep : Bool
  gmin : ℕ

namespace Scheme
variable (A : Scheme V)
def linked (i : V) := ∃ j, i ≠ j ∧ s(i,j) ∈ A.B
def move (i : V) (e : Sym2 V) (j : V) := e ∉ A.B ∧
  ((¬ A.linked i ∧ ∃ y, i ≠ y ∧ e = s(i,y) ∧ (j = i ∨ j = y)) ∨
    ∃ v, i ≠ v ∧ s(i,v) ∈ A.B ∧ ∃ x, (x=i ∨ x=v) ∧ x ≠ j ∧ e = s(x,j))
def cross (e : Sym2 V) (j : V) :=
  j ∉ A.r.H.verts ∧ ∃ i ∈ A.r.H.verts, e = s(i,j)
def net : Network V where
  measured := A.r.H.verts
  go := A.move
  back := A.cross
  pay i := if A.linked i then A.gain else 1

/-- Used for both selected and prescribed endpoints. -/
structure Valid : Prop where
  marked : ∀ e ∈ A.B, ¬ e.IsDiag → e ∉ A.r.H.edgeSet → e ∈ A.r.F
  disjoint : Disjoint A.B A.r.reg
  matching : ∀ D : (⊤ : SimpleGraph V).Subgraph,
    Disjoint A.r.H.edgeSet D.edgeSet →
    IsMatching Route.meet (D.edgeSet \ A.r.reg)
  regular : ∀ i j, i ∈ A.r.H.verts → j ∉ A.r.H.verts → s(i,j) ∈ A.r.reg
  gain : 1 ≤ A.gain
  conn : A.deep = false → A.r.H.Connected

omit [Fintype V] in
lemma outside_pair (h : A.Valid) (hi : i ∉ A.r.H.verts) (hb : s(i,j) ∈ A.B) :
    j ∉ A.r.H.verts := by
  intro hj
  have hr := h.regular j i hj hi
  rw [Sym2.eq_swap] at hr
  exact Set.disjoint_left.mp h.disjoint hb hr

omit [Fintype V] in
lemma incoming (h : A.Valid) (ne : i ≠ j) (hb : s(i,j) ∉ A.B) (hl : A.linked j)
    (hout : i ∉ A.r.H.verts ∨ j ∉ A.r.H.verts)
    (heH : s(i,j) ∉ A.r.H.edgeSet) :
    s(i,j) ∈ A.r.reg := by
  by_cases hj : j ∈ A.r.H.verts
  · have hi : i ∉ A.r.H.verts := hout.resolve_right (fun hnj => hnj hj)
    have hr := h.regular j i hj hi
    rwa [Sym2.eq_swap] at hr
  · obtain ⟨u, nu, hv⟩ := hl
    have hu : u ∉ A.r.H.verts := by
      intro hu
      have hr := h.regular u j hu hj
      rw [Sym2.eq_swap] at hr
      exact Set.disjoint_left.mp h.disjoint hv hr
    have hju : s(j, u) ∉ A.r.H.edgeSet :=
      fun he => hj (A.r.H.edge_vert (show A.r.H.Adj j u from he))
    let D : (⊤ : SimpleGraph V).Subgraph :=
      (⊤ : SimpleGraph V).subgraphOfAdj ((SimpleGraph.top_adj i j).2 ne) ⊔
        (⊤ : SimpleGraph V).subgraphOfAdj ((SimpleGraph.top_adj j u).2 nu)
    have hD : Disjoint A.r.H.edgeSet D.edgeSet := by
      rw [Set.disjoint_left]
      intro e he hm
      rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj] at hm
      rcases hm with hm | hm
      · exact heH (by rwa [← Set.mem_singleton_iff.mp hm])
      · exact hju (by rwa [← Set.mem_singleton_iff.mp hm])
    have hijD : s(i, j) ∈ D.edgeSet := by
      rw [Subgraph.edgeSet_sup]
      exact Or.inl (by simp [edgeSet_subgraphOfAdj])
    have hjuD : s(j, u) ∈ D.edgeSet := by
      rw [Subgraph.edgeSet_sup]
      exact Or.inr (by simp [edgeSet_subgraphOfAdj])
    by_contra hn
    exact h.matching D hD _ ⟨hijD, hn⟩ _
      ⟨hjuD, Set.disjoint_left.mp h.disjoint hv⟩
      ⟨fun he => hb (he.symm ▸ hv), j, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

def first (A : Scheme V) : {n : ℕ} → FullWalk V n → Prop
  | 0, _ => False
  | _+1, W => First A.r W

def origin (ret : Bool) (W : FullWalk V n) := ret = true →
  A.first W ∧ Disjoint A.r.H.edgeSet W.support.edgeSet

def poised (W : FullWalk V n) := A.linked (W.verts 0) →
  ∀ i : Fin n, i.val = 0 → W.edges i ∈ A.r.reg ∧ W.verts i.castSucc ≠ W.verts i.succ

structure Path (ret : Bool) (E : Edges V l) (W : FullWalk V n) (z : ℝ≥0∞) : Prop where
  trace : Trace A.B E W
  price : z = A.gain^(Route.visits W A.B).card
  inbound : Outside.inbound W A.r.reg A.B
  poised : A.poised W
  origin : A.origin ret W
  clear : Disjoint A.r.H.edgeSet W.support.edgeSet

end Scheme

end
end NewtonI.Outside

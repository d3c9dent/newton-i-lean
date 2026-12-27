import NewtonI.Outside.Scheme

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

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

omit [Fintype V]
lemma preserve (h : A.origin ret W) (ho : W.verts 0 ∉ A.r.H.verts)
    (j : V) (ne : W.verts 0 ≠ j) (b : Bool) : A.origin ret (step W j ne b) := by
  intro ht
  obtain ⟨h₁,h₂⟩ := h ht
  constructor
  · cases n with
    | zero => exact False.elim h₁
    | succ n =>
      change First A.r W at h₁
      change First A.r (step W j ne b)
      have ls (n : ℕ) : Fin.last (n+1) = (Fin.last n).succ := rfl
      simpa only [First,step,ls,← Fin.succ_castSucc,Fin.cons_succ] using h₁
  rw [step_edges,Set.disjoint_left]
  intro e he m
  rcases m with rfl|m
  · exact ho (show A.r.H.Adj (W.verts 0) j from he).fst_mem
  exact Set.disjoint_left.mp h₂ he m

omit [Fintype V]
lemma edge_outside {u v : V} (hu : u ∉ A.r.H.verts) :
    s(u, v) ∉ A.r.H.edgeSet :=
  fun he => hu (A.r.H.edge_vert (show A.r.H.Adj u v from he))

omit [Fintype V]
lemma clear_step (hc : Disjoint A.r.H.edgeSet W.support.edgeSet)
    (hne : s(W.verts 0, j) ∉ A.r.H.edgeSet) (ne : W.verts 0 ≠ j) (b : Bool) :
    Disjoint A.r.H.edgeSet (step W j ne b).support.edgeSet := by
  rw [step_edges, Set.disjoint_left]
  intro e he m
  rcases m with rfl | m
  · exact hne he
  · exact Set.disjoint_left.mp hc he m

lemma empty (i : V) : A.Path false (Fin.elim0 : Edges V 0) (start i) 1 := by
  refine ⟨start_empty _ i,by simp [Route.visits],fun p => p.elim0,
    fun _ p => p.elim0,by simp [origin],?_⟩
  rw [Set.disjoint_left]
  intro e _ m
  rw [ForceWalk.support_edgeSet] at m
  exact m.elim fun a => nomatch a

lemma real_step (h : A.Valid) (ht : Trace A.B E W)
    (hz : z = A.gain^(Route.visits W A.B).card)
    (ha : inbound W A.r.reg A.B)
    (ne : W.verts 0 ≠ j) (hb : s(W.verts 0,j) ∉ A.B) (b : Bool)
    (hs : b = false → ¬ A.linked (W.verts 0))
    (ho : A.origin ret (step W j ne b))
    (hcl : Disjoint A.r.H.edgeSet W.support.edgeSet)
    (hne : s(W.verts 0, j) ∉ A.r.H.edgeSet)
    (hout : W.verts 0 ∉ A.r.H.verts ∨ j ∉ A.r.H.verts) :
    A.Path ret (Fin.cons s(W.verts 0,j) E : Edges V (l+1)) (step W j ne b) z := by
  refine ⟨ht.push j ne b hb,?_,ha.add j ne b (fun hh => (hb hh).elim),?_,ho,
    A.clear_step hcl hne ne b⟩
  · rw [visits_step,ite_eq_right hb,zero_add,hz]
  intro hl p hp
  have he : p = 0 := Fin.ext hp
  subst p
  cases b with
  | false => exact False.elim (hs rfl (by simpa [step] using hl))
  | true =>
    have hm : A.linked j := by simpa [step] using hl
    simpa [step] using And.intro (A.incoming h ne hb hm hout hne) ne.symm

lemma launch (h : A.Valid) (hi : i ∈ A.r.H.verts) (hj : j ∉ A.r.H.verts)
    (ne : (start i).verts 0 ≠ j) :
    A.Path true (Network.single s(i,j)) (step (start i) j ne true) 1 := by
  have h₀ := A.empty i
  have hm : s(i,j) ∉ A.B := fun hb => Set.disjoint_left.mp h.disjoint hb (h.regular i j hi hj)
  refine A.real_step h h₀.trace h₀.price h₀.inbound ne hm true (by simp) ?_ h₀.clear ?_
    (Or.inr hj)
  · intro _
    constructor
    · simpa [first,First,step,start] using And.intro hi hj
    rw [Set.disjoint_left]
    intro e he m
    rw [ForceWalk.support_edgeSet] at m
    obtain ⟨p,rfl⟩ := m
    have ep : p = 0 := Fin.ext (by omega)
    rw [ep] at he
    exact hj (show A.r.H.Adj i j from he).snd_mem
  · change s(i, j) ∉ A.r.H.edgeSet
    rw [Sym2.eq_swap]
    exact A.edge_outside hj

end Scheme

end
end NewtonI.Outside

import NewtonI.Outside.Bounds
import CoulombR3.Section3.WordsAxis
import CoulombR3.Section3.ExternalBills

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

/-- The real list in increasing time order inside the full reversed walk. -/
structure Trace (B : Set (Sym2 V)) (E : Edges V l) (W : FullWalk V n) : Prop where
  clean : ∀ j, E j ∉ B
  placed : ∃ ι : Fin l → Fin n, StrictMono ι ∧ (∀ j, W.edges (ι j) = E j) ∧
    ∀ j, W.edges j ∉ B → ∃ i, ι i = j

def realPart (H : (⊤ : SimpleGraph V).Subgraph) (B : Set (Sym2 V)) := H.deleteEdges B
omit [Fintype V] in
lemma real_edge : e ∈ (realPart H B).edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ B := by
  induction e using Sym2.inductionOn with | _ x y => rfl

lemma frame (H : (⊤ : SimpleGraph V).Subgraph) (B : Set (Sym2 V)) :
    Frame (realPart H B) H B := by
  constructor
  · intro e h
    simp only [Words.support,Set.Finite.mem_toFinset,real_edge] at h ⊢
    exact h.1
  intro e h
  simp only [Words.support,Set.Finite.mem_toFinset,real_edge] at h ⊢
  simp [h]

omit [Fintype V] in
lemma start_empty (B : Set (Sym2 V)) (i : V) : Trace B (Fin.elim0 : Edges V 0) (start i) :=
  ⟨fun j => j.elim0,Fin.elim0,fun {_ _} _ => Fin.elim0 ‹Fin 0›,fun j => j.elim0,fun j => j.elim0⟩

namespace Trace
variable (h : Trace B E W)
include h

omit [Fintype V] in
lemma insert (j : V) (ne : W.verts 0 ≠ j) (b : Bool) (hb : s(W.verts 0,j) ∈ B) :
    Trace B E (step W j ne b) := by
  obtain ⟨ι,hm,ha,hc⟩ := h.placed
  refine ⟨h.clean,fun x => (ι x).succ,fun _ _ h => Fin.succ_lt_succ_iff.mpr (hm h),?_,?_⟩
  · intro x
    simpa [step] using ha x
  intro p hp
  cases p using Fin.cases with
  | zero => exact False.elim (hp (by simpa [step] using hb))
  | succ p =>
    obtain ⟨x,rfl⟩ := hc p (by simpa [step] using hp)
    exact ⟨x,rfl⟩

omit [Fintype V] in
lemma push (j : V) (ne : W.verts 0 ≠ j) (b : Bool) (hb : s(W.verts 0,j) ∉ B) :
    Trace B (Fin.cons s(W.verts 0,j) E : Edges V (l+1)) (step W j ne b) := by
  obtain ⟨ι,hm,ha,hc⟩ := h.placed
  let u : Fin (l+1) → Fin (n+1) := Fin.cons 0 (fun j => (ι j).succ)
  refine ⟨?_,u,?_,?_,?_⟩
  · intro p
    cases p using Fin.cases with
    | zero => simpa using hb
    | succ p => simpa using h.clean p
  · intro p q hp
    cases p using Fin.cases <;> cases q using Fin.cases <;> simp [u] at hp ⊢
    exact hm hp
  · intro p
    cases p using Fin.cases with
    | zero => simp [u,step]
    | succ p => simp [u,step,ha]
  intro p hp
  cases p using Fin.cases with
  | zero => exact ⟨0,by simp [u]⟩
  | succ p =>
    obtain ⟨x,rfl⟩ := hc p (by simpa [step] using hp)
    exact ⟨x.succ,by simp [u]⟩

omit [Fintype V] in
lemma covers : (realPart W.support B).edgeSet = Set.range E := by
  obtain ⟨ι,hm,ha,hc⟩ := h.placed
  ext e
  rw [real_edge,ForceWalk.support_edgeSet]
  constructor
  · rintro ⟨⟨p,rfl⟩,hb⟩
    obtain ⟨x,rfl⟩ := hc p hb
    exact ⟨x,(ha x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨_,ha x⟩,h.clean x⟩

end Trace

end
end NewtonI.Outside

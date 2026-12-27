import NewtonI.Outside.Letters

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

/-- A placeholder encountered on a backwards expansion is preceded by
a genuine move on a regular edge. In chronological coordinates that
move lies immediately to the right of the placeholder. -/
def inbound (W : FullWalk V n) (Reg B : Set (Sym2 V)) :=
  ∀ p q : Fin n, p.val+1 = q.val → W.edges p ∈ B →
    W.edges q ∈ Reg ∧ W.verts q.castSucc ≠ W.verts q.succ

omit [Fintype V] in
lemma arriving (h : inbound W Reg B) : Route.entering (backwards W) Reg B := by
  intro i j he hb
  have hi : j.rev.val+1 = i.rev.val := by simp; omega
  obtain ⟨hr,hc⟩ := h _ _ hi hb
  exact ⟨hr,by simpa only [backwards,Fin.rev_succ,Fin.rev_castSucc] using hc.symm⟩

omit [Fintype V] in
lemma inbound.add (h : inbound W Reg B) (j : V) (ne : W.verts 0 ≠ j) (b : Bool)
    (ha : s(W.verts 0,j) ∈ B → ∀ i : Fin n, i.val = 0 →
      W.edges i ∈ Reg ∧ W.verts i.castSucc ≠ W.verts i.succ) :
    inbound (step W j ne b) Reg B := by
  intro p q he hb
  cases q using Fin.cases with
  | zero => simp at he
  | succ q =>
    simp only [step,Fin.cons_succ,← Fin.succ_castSucc]
    cases p using Fin.cases with
    | zero =>
      exact ha (by simpa [step] using hb) q (by simp at he; omega)
    | succ p =>
      exact h p q (by simp at he; omega) (by simpa [step] using hb)

omit [Fintype V] in
lemma visits_step (B : Set (Sym2 V)) (W : FullWalk V n) (j : V) (ne : W.verts 0 ≠ j)
    (b : Bool) :
    (Route.visits (step W j ne b) B).card =
      (if s(W.verts 0,j) ∈ B then 1 else 0) + (Route.visits W B).card := by
  rw [Route.visits,Route.visits,Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,
    Finset.sum_filter,Finset.sum_filter,Fin.sum_univ_succ]
  simp only [step,Fin.cons_zero,Fin.cons_succ]

end
end NewtonI.Outside

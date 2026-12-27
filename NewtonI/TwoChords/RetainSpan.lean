-- Adapted from CoulombR3/Section3/RetainSpan.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerHigh
import CoulombR3.Section3.RetainSeparate
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

lemma ring_band (l : Ring G) (h : Wide l.arcs τ d) (p : 0 < d)
    (ok : ∀ e ∈ l.arcs, τ e ∈ B.interval) (hc : 4 ≤ a) :
    ∃ n, octave d n ≤ 1 ∧ NewtonI.Lag.window B a (octave d n) (τ ∘ l.label) := by
  obtain ⟨e,m,f,t,h⟩ := h
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image l.arcs τ ⟨e,m⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image l.arcs τ ⟨f,t⟩
  have dom (x) (hx : x ∈ l.arcs) (y) (hy : y ∈ l.arcs) : |τ x-τ y| ≤ τ i-τ j :=
    abs_le.mpr (by constructor <;> linarith [hi' x hx,hi' y hy,hj' x hx,hj' y hy])
  have q := h.trans (dom _ m _ t)
  obtain ⟨n,lw,up⟩ := exists_nat_pow_near ((one_le_div p).mpr q) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ p] at lw
  rw [div_lt_iff₀ p,pow_succ] at up
  have m₁ := ok _ hi
  have m₂ := ok _ hj
  have w : 0 < octave d n := by unfold octave;positivity
  refine ⟨n, ?_,fun x => ok _ (l.in_arcs x),?_,?_⟩
  · unfold octave
    linarith [m₁.2,m₂.1,NewtonI.Spread.shortTime B,B.span]
  · obtain ⟨x,rfl⟩ := l.from_label hi
    obtain ⟨y,rfl⟩ := l.from_label hj
    refine ⟨x,y,le_trans ?_ (le_abs_self _)⟩
    dsimp [octave];linarith
  · intro x y
    refine (dom _ (l.in_arcs x) _ (l.in_arcs y)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hc w.le))
    unfold octave;linarith



end
end NewtonI.TwoChords

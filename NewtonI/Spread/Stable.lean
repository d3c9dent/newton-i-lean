-- Adapted from CoulombR3/Section3/SpreadStable.lean for Newton-I §8.7.
import NewtonI.Spread.Persistence
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {E t w d H : ℝ}
namespace Loop
variable (c : Loop V)

def active (B : Coarse.Kit) (d : ℝ) (τ : V → ℝ) :=
  (∀ i, τ i ∈ B.interval) ∧ window B 2 d (skim c.rim τ)

lemma stable (h : c.active B d τ) (g : 6 ≤ C) (r : 0 < d)
    {τ' : V → ℝ} (m : ∀ i, τ' i ∈ B.interval) (z : ∀ i, |τ' i - τ i| ≤ d/4) :
    c.ok B C (d/2) τ' := by
  have both (i j : c.rim) : |τ' i-τ' j| ≤ |τ i-τ j|+d/2 ∧
      |τ i-τ j| ≤ |τ' i-τ' j|+d/2 := by
    have a := abs_le.mp (z i)
    have b := abs_le.mp (z j)
    constructor
    · rw [abs_le]
      constructor <;> linarith [le_abs_self (τ i-τ j),neg_le_abs (τ i-τ j)]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (τ' i-τ' j),neg_le_abs (τ' i-τ' j)]
  refine ⟨m,fun i => m i,?_,?_⟩
  · obtain ⟨i,j,f⟩ := h.2.2.1
    exact ⟨i,j,by have := (both i j).2; unfold skim at *; linarith⟩
  · intro i j
    exact (both i j).1.trans (by have := h.2.2.2 i j; unfold skim at this; nlinarith)

lemma short (h : c.active B d τ) : d ≤ B.T - -B.Tbar ∧ d/2 ≤ 1 := by
  obtain ⟨i,j,f⟩ := h.2.2.1
  have a := h.1 i.val
  have b := h.1 j.val
  have m : d ≤ B.T - -B.Tbar :=
    f.trans (abs_le.mpr (by unfold skim; constructor <;> linarith [a.1,a.2,b.1,b.2]))
  exact ⟨m,by linarith [shortTime B,B.span]⟩
end Loop

lemma subwindow (m : t ∈ B.interval) (a : 0 ≤ w) (b : 2*w ≤ B.T - -B.Tbar) :
    ∃ u, ∀ x ∈ Icc u (u+w), x ∈ B.interval ∧ |x-t| ≤ w := by
  rcases le_or_gt (t+w) B.T with h|h
  · refine ⟨t,fun x l => ?_⟩
    exact ⟨⟨m.1.trans l.1,l.2.trans h⟩,abs_le.mpr (by constructor <;> linarith [l.1,l.2])⟩
  refine ⟨t-w,fun x l => ?_⟩
  exact ⟨⟨by linarith [l.1],by linarith [m.2,l.2]⟩,
    abs_le.mpr (by constructor <;> linarith [l.1,l.2])⟩

end
end NewtonI.Spread

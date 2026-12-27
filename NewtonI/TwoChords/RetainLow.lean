-- Adapted from CoulombR3/Section3/RetainLow.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainCover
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

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

variable {R₁ : ℝ} {h : CoulombR3.Section3.Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

variable (g : Twice G) (rd : M.ready (allFree data V) G Finset.univ)
    (count : Fintype.card V ≤ k) (hc : 4 ≤ M.C) (fit : ∀ e, M.p e ≤ M.C * M.q e)
    (big : 0 ≤ R) (pd : 0 < d)

include g rd count hc fit big pd in
/-- §3.21, l:intlow for the two-chord model. The given cycle need not be
induced. A chord can cost a factor two in the minimum span. The sum over
all smaller inverse spans is geometric. -/
theorem low_bound (cy : c.IsCycle) :
    M.low B data.field G c.edges.toFinset R d ≤
      16 * lowConst B data.field M.C R k * M.fee * ENNReal.ofReal d⁻¹ := by
  obtain ⟨i,j,s,t⟩ := choose_rings g cy
  have price₀ (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) :
      (∫⁻ P, sumBands (d/2) (M.bandMajor data l R) P) ≤
        lowConst B data.field M.C R k * M.fee * ENNReal.ofReal (d/2)⁻¹ * 4 :=
    sumBands_le (by positivity) (fun _ => M.bandMajor_m ..)
      (fun _ a h => phase_band g rd count hc fit big l a h)
  unfold low
  refine (lintegral_mono (cover_times hc pd s t data R)).trans ?_
  have mi : Measurable (sumBands (d/2) (M.bandMajor data i R)) :=
    sumBands_m fun _ => M.bandMajor_m ..
  rw [lintegral_add_left mi]
  refine (add_le_add (price₀ i) (price₀ j)).trans_eq ?_
  rw [←two_mul,show (d/2)⁻¹ = d⁻¹ * 2 by field_simp,
    ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal 2 = 2 by norm_num,
    show (16:ℝ≥0∞) = 2*2*4 by norm_num]
  ac_rfl

end Model

end
end NewtonI.TwoChords

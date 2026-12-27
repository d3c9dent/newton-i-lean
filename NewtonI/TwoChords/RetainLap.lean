-- Adapted from CoulombR3/Section3/RetainLap.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainTimed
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

def lap (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P₀ : l.rim → PhasePoint) (t : l.rim → ℝ) :=
  if P₀ ∈ boxPhase R l.rim ∧ NewtonI.Lag.window B M.C d t then
    ∏ i, edgeW B L l.circ M.C (M.p ∘ l.label) (M.q ∘ l.label) P₀ t i else 0

def lapMass (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P₀ : l.rim → PhasePoint) :=
  ∫⁻ t, M.lap B L l R d P₀ t

lemma lap_m (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) :
    Measurable (uncurry (M.lap B L l R d)) := by
  have w : MeasurableSet {z : (l.rim → PhasePoint) × (l.rim → ℝ) |
      z.1 ∈ boxPhase R l.rim ∧ NewtonI.Lag.window B M.C d z.2} :=
    (measurable_fst boxPhase_m).inter (measurable_snd NewtonI.Lag.window_m)
  refine Measurable.ite w (Finset.measurable_prod _ (fun i _ => ?_)) measurable_const
  have h (j : l.rim) : Measurable (fun z : (l.rim → PhasePoint) × (l.rim → ℝ) =>
      move B L (z.2 i) (z.1 j)) :=
    (move_m B L).comp (((show Measurable (fun z : l.rim → ℝ => z i) from measurable_pi_apply i).comp measurable_snd).prodMk
      ((show Measurable (fun z : l.rim → PhasePoint => z j) from measurable_pi_apply j).comp measurable_fst))
  have a := h i
  have b := h (l.circ.pred i)
  exact Measurable.ite ((Known.le (a.fst.sub b.fst).norm measurable_const).both
    (Known.le (a.snd.sub b.snd).norm measurable_const)) measurable_const measurable_const

lemma lapMass_m (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) : Measurable (M.lapMass B L l R d) :=
  (M.lap_m ..).lintegral_prod_right'

lemma lap_integral (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) :
    ∫⁻ z, M.lapMass B L l R d z =
      cycleIntegral B L l.circ M.C R d (M.p ∘ l.label) (M.q ∘ l.label) := by
  unfold lapMass cycleIntegral
  rw [lintegral_lintegral_swap (M.lap_m ..).aemeasurable,←lintegral_indicator NewtonI.Lag.window_m]
  apply lintegral_congr
  intro t
  by_cases e : NewtonI.Lag.window B M.C d t
  · rw [indicator_of_mem (show t ∈ {τ | NewtonI.Lag.window B M.C d τ} from e),
      ←lintegral_indicator boxPhase_m]
    exact lintegral_congr fun z => by simp [lap,e,indicator]
  rw [indicator_of_notMem (show t ∉ {τ | NewtonI.Lag.window B M.C d τ} from e)]
  simp [lap,e]

lemma arcs_prod (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (P : V → PhasePoint) (τ : Sym2 V → ℝ) :
    (∏ e ∈ l.arcs, M.test (fun i => path B L (P i)) e (τ e)) =
      ∏ i, edgeW B L l.circ M.C (M.p ∘ l.label) (M.q ∘ l.label) (CoulombR3.Section3.Spread.skim l.rim P)
        (τ ∘ l.label) i := by
  rw [←Finset.prod_coe_sort, ← l.name.prod_comp]
  rfl

end Model

end
end NewtonI.TwoChords

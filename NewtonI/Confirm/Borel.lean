-- Adapted from CoulombR3/Section3/ConfirmBorel.lean for Newton prefixes.
import NewtonI.Confirm.Sum
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open FirstEquality
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.Lag (box box_mem box_m)
open NewtonI.Lag
open CoulombR3.Section3.Spread
open NewtonI.TwoChords.Residence
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.TwoChords.Paper (speed speed_pos speed_top Slots)
open NewtonI.Timing
open NewtonI.Physical (Trial)


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K b t s d μ : ℝ}
    {A : Cover.Family} {P : Trial A}
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid n V} {M : NewtonI.TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

variable {Z₁ : Ω → V → PhasePoint} {Y₁ : Ω → V → ℝ → PhasePoint} {τ₁ : Ω → Sym2 V → ℝ}

lemma gap_known (m : Measurable τ₁) : Known fun x => Wide E (τ₁ x) d := by
  refine Known.take fun e _ => Known.take fun f _ => Known.le measurable_const ?_
  exact (((measurable_pi_apply e).comp m).sub ((measurable_pi_apply f).comp m)).abs

lemma stamps_high (h : Model.Family Y₁) (m : Measurable τ₁) :
    Measurable fun x => M.stamped G.edgeFinset (M.window B G S (Y₁ x)) (Y₁ x) (τ₁ x) := by
  apply Finset.measurable_prod
  intro i _
  have u := (measurable_pi_apply i).comp m
  exact (h.test u i).indicator (h.window u)

lemma natural_family (z : Measurable Z₁) :
    Model.Family (fun x => natural B L (Z₁ x)) :=
  fun i => (move_m B L).comp (measurable_snd.prodMk
    (((measurable_pi_apply i).comp z).comp measurable_fst))

lemma stamps_low (z : Measurable Z₁) (m : Measurable τ₁) :
    Measurable fun x => M.lowPoint B L G E R d (Z₁ x) (τ₁ x) := by
  have a : Known fun x => Z₁ x ∈ boxPhase R V := z boxPhase_m
  refine Measurable.ite (a.both (gap_known m)) ?_ measurable_const
  apply Finset.measurable_prod
  intro i _
  have u := (measurable_pi_apply i).comp m
  have h := natural_family (B:=B) (L:=L) z
  exact (h.test u i).indicator (Model.Family.strict h u)

lemma high_borel (h : Model.Family Y₁) (m : Measurable τ₁) :
    Measurable fun x => l.highPoint G S (Y₁ x) B (τ₁ x) := by
  apply Finset.measurable_sum
  intro i _
  by_cases b : l.valid G S i
  · simp only [ite_eq_left b]
    exact stamps_high h m
  simp only [ite_eq_right b];exact measurable_const

lemma low_borel (z : Measurable Z₁) (m : Measurable τ₁) :
    Measurable fun x => l.lowPoint G E B L R d (Z₁ x) (τ₁ x) := by
  apply Finset.measurable_sum
  intro i _
  by_cases b : l.valid G Finset.univ i
  · simp only [ite_eq_left b]
    exact stamps_low z m
  simp only [ite_eq_right b];exact measurable_const

end Paper

end
end NewtonI.TwoChords

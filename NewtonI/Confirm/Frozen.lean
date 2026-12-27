-- Adapted from CoulombR3/Section3/ConfirmFrozen.lean for Newton prefixes.
import NewtonI.Confirm.Reconstruct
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
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open NewtonI.Anchor
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
open CoulombR3.Section3.TwoChords.Paper (rows reversed deposit excess excess_m excess_mul excess_le clocks clocks_m split_left stitch)
open NewtonI.Spread (Layout)
variable {g : Frame D I} {X₀ : ℝ → NewtonI.Anchor.Pair}

variable (g : Frame D I)


def frozen (data : RoughFieldData B.Tbar B.T) (m : Continuous X₀) : Scene B V where
  data := data
  view i z t := g.view B data.field X₀ i t z
  borel i := g.view_m B data.field (fun _ v => m.measurable.comp v) i measurable_snd measurable_fst
  cont i z := by
    unfold Frame.view
    split_ifs
    · exact m.fst.continuousOn
    · exact m.snd.continuousOn
    exact (Model.allFree data V).cont i z

lemma frozen_free (data : RoughFieldData B.Tbar B.T) (m : Continuous X₀) :
    ∀ i ∈ sites g, (frozen g data m).view i = path B data.field := by
  intro i mi
  have e := (site_iff g _).mp mi
  funext z t
  simp only [frozen,Frame.view,ite_eq_right e.1,ite_eq_right e.2,path]

theorem fixed_phases (data : RoughFieldData B.Tbar B.T)
    (m : Continuous X₀) (j : RoughPin) (u₀ : Others g.slot → ℝ)
    {F : (V → PhasePoint) → ℝ≥0∞} (f : Measurable F) :
    (∫⁻ p, F (g.plant B data.field X₀ (merge g.slot j (stitch u₀ p)))) =
      Model.mass (sites g) F 0 := by
  have e : Measurable fun p => F (g.plant B data.field X₀ (merge g.slot j (stitch u₀ p))) := by
    apply f.comp
    apply Measurable.of_eval
    intro i
    exact g.plant_m _ _ (fun _ v => m.measurable.comp v)
      (merge_m measurable_const (by unfold stitch;fun_prop)) _
  rw [← (scan_mp g B X₀ u₀ data).lintegral_comp e]
  apply lintegral_congr
  intro p
  rw [reconstruct]
  rfl

end Paper

end
end NewtonI.TwoChords

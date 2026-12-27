-- Adapted from CoulombR3/Section3/SpreadChange.lean for Newton-I §8.7.
import NewtonI.Spread.Probe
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
variable {B : Coarse.Kit} {L : RoughSpatialField} {C R D₁ a b : ℝ}
    {data : RoughFieldData B.Tbar B.T} {p q τ : V → ℝ} {P : V → PhasePoint}
    {F : V → V} {s : Finset V} {K : ℝ≥0∞} {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]

variable {o u v y : V} {tree : D.IsTree} {z : PhasePoint} {t : I → ℝ} {s₀ : ℝ}
    {x : I → PhasePoint} {a₀ : I ≃ {y : V // y ≠ o}}


namespace Layout
variable (h : Layout D I) {y₁ : (I → PhasePoint) × PhasePoint}

variable {len : 2 ≤ D.dist u v} {c₀ : Loop V} {pp qq : I → ℝ} {w₀ : Config I}

def pull (u v : V) (B : Coarse.Kit) (L : RoughSpatialField)
    (τ : V → ℝ) (P : V → PhasePoint) : Config I × ℝ :=
  let x := liftOut (h.reindex u v) τ
  (pack x.1 (h.readout B L x.1 P), x.2)

lemma change (u v : V) (data : RoughFieldData B.Tbar B.T)
    (f : Config I × ℝ → ℝ≥0∞) (m : Measurable f) :
    (∫⁻ t, ∫⁻ z, ∫⁻ s, f (pack t z,s) ∂volume ∂(volume.prod volume)) =
      ∫⁻ τ, ∫⁻ P, f (h.pull u v B data.field τ P) := by
  let g (t : (I → ℝ) × ℝ) (z : (I → PhasePoint) × PhasePoint) := f (pack t.1 z,t.2)
  have mg : Measurable (uncurry g) :=
    m.comp ((pack_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  let j (t : (I → ℝ) × ℝ) := ∫⁻ z, g t z ∂(volume.prod volume)
  have mj : Measurable j := mg.lintegral_prod_right'
  trans ∫⁻ x, j x ∂(volume.prod volume)
  · rw [lintegral_prod _ mj.aemeasurable]
    apply lintegral_congr
    intro t
    have k : Measurable (pack t) := pack_measurable.comp (measurable_const.prodMk measurable_id)
    exact lintegral_lintegral_swap (m.comp ((k.comp measurable_fst).prodMk measurable_snd)).aemeasurable
  rw [← (lift_mp (h.reindex u v)).lintegral_comp mj]
  apply lintegral_congr
  intro τ
  let y := liftOut (h.reindex u v) τ
  have k : Measurable (g y) := mg.comp (measurable_const.prodMk measurable_id)
  exact ((h.readout_mp data y.1).1.lintegral_comp k).symm
end Layout

end
end NewtonI.Spread

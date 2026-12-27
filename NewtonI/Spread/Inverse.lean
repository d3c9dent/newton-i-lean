-- Adapted from CoulombR3/Section3/SpreadInverse.lean for Newton-I §8.7.
import NewtonI.Spread.Layout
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

lemma at_pin (i : I) (m : t i ∈ B.interval) (y₁ : (I → PhasePoint) × PhasePoint) :
    (h.readout B L t (h.initial B L (pack t y₁))).1 i = y₁.1 i := by
  let p := h.pins (pack t y₁).1
  have e : p (h.index i).val = (t i,y₁.1 i) := h.eq _ i
  have a := far_pos h.tree (h.index i).property
  have v := child (p:=p) (tree:=h.tree) (L:=L) (s:=h.epoch (pack t y₁).1) (z:=y₁.2) a
    (show (p (h.index i).val).1 ∈ B.interval by rw [e];exact m)
  rw [e] at v
  rw [readout,phases_at,diff,h.at_index,first_stem a,move_at m,move_at m]
  exact sub_eq_iff_eq_add'.mpr v

lemma restore (data : RoughFieldData B.Tbar B.T) (m : ∀ i, t i ∈ B.interval)
    (P : V → PhasePoint) :
    h.initial B data.field (pack t (h.readout B data.field t P)) = P := by
  apply (h.readout_mp data t).2
  generalize h.readout B data.field t P = y
  apply Prod.ext
  · exact funext fun i => h.at_pin i (m i) _
  change update _ h.root _ h.root = _
  rw [update_self]
  exact h.at_root t _
end Layout

end
end NewtonI.Spread

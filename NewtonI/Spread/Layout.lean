-- Adapted from CoulombR3/Section3/SpreadLayout.lean for Newton-I §8.7.
import NewtonI.Spread.Exchange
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


structure Layout (D : SimpleGraph V) (I : Type) where
  tree : D.IsTree
  root : V
  index : I ≃ {i : V // i ≠ root}
  pins : (I → RoughPin) → V → RoughPin
  mpins : Measurable pins
  eq : ∀ p i, pins p (index i).val = p i
  fixed : ∀ p, pins p root = 0
  epoch : (I → RoughPin) → ℝ
  timed : Timed epoch

namespace Layout
variable (h : Layout D I)

def initial (B : Coarse.Kit) (L : RoughSpatialField) (y : Config I) : V → PhasePoint :=
  smooth B L h.tree h.root (h.pins y.1) (h.epoch y.1) y.2

set_option maxHeartbeats 200000 in
lemma initial_m : Measurable (h.initial B L) := by
  have k : Measurable fun p : Config I => NewtonI.Spread.start B L (h.epoch p.1) p.2 := by
    refine L.pulse_flow_measurable (g:=fun _ : Config I => fun _ => 0)
      measurable_const (fun _ => integrableOn_zero) ?_ measurable_const
      (fun p => (Coarse.rootTime B (h.epoch p.1)).property) (fun _ => B.zero) measurable_snd
    exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp (h.timed.meas.comp measurable_fst)
  have m (v : V) : Measurable fun p : Config I => smooth B L h.tree h.root (h.pins p.1) (h.epoch p.1) p.2 v :=
    roughArrayForest_phase_measurable D h.tree h.root (still B V) L (B.zero) ∅
      (fun y : Config I => h.pins y.1) (fun p _ => NewtonI.Spread.start B L (h.epoch p.1) p.2)
      (fun i => (measurable_pi_apply i).comp (h.mpins.comp measurable_fst)) (fun _ => k) v
  exact Measurable.of_eval m

def schedule (t : I → ℝ) (y : V) :=
  if a : y ≠ h.root then t (h.index.symm ⟨y,a⟩) else 0

lemma at_index (t : I → ℝ) (i : I) : h.schedule t (h.index i).val = t i := by
  simp [schedule,(h.index i).property]

def stamp (t : I → ℝ) := h.epoch (fun i => (t i,0))

def readout (B : Coarse.Kit) (L : RoughSpatialField) (t : I → ℝ) :=
  phases h.tree h.index B L (h.schedule t) (h.stamp t)

lemma readout_mp (data : RoughFieldData B.Tbar B.T) (t : I → ℝ) :
    MeasurePreserving (h.readout B data.field t) volume (volume.prod volume) ∧
      Injective (h.readout B data.field t) :=
  phases_mp h.tree h.index data _ _

lemma at_root (t : I → ℝ) (y : (I → PhasePoint) × PhasePoint) :
    move B L (h.stamp t) (h.initial B L (pack t y) h.root) = y.2 := by
  have e : h.epoch (pack t y).1 = h.stamp t := h.timed.same _ _ (fun _ => rfl)
  unfold initial smooth
  rw [e,RoughRootedForest.vertexPhase_parent]
  simp only [roughArrayForest,dist_self,lt_self_iff_false,dite_false,ite_false,
    Finset.notMem_empty]
  let a := Coarse.rootTime B (h.stamp t)
  exact (L.flow_restart a.property (B.zero) a.property (g:=fun _ => 0)
    integrableOn_zero y.2).trans ((L.flow a.property _).initial a.property _)
end Layout

end
end NewtonI.Spread

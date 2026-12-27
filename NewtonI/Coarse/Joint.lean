import NewtonI.Coarse.Desk

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

namespace Desk
variable (j : Desk q x) (B : Kit) (L : RoughSpatialField)

abbrev Tape (H : Full n) := (H.verts → RoughPin) × PhasePoint

def phase (p : Tape H) (y : H.verts) :=
  (roughArrayForest q.tree j.tree x (pulses B j.tree x j.marks p.1) (B.zero) ∅ p.1).vertexPhase
    L (B.zero) (fun _ => p.2) y

def path (p : Tape H) (y : H.verts) :=
  roughOrbit q.tree j.tree x L (pulses B j.tree x j.marks) (B.zero) (fun _ => p.2) p.1 y

lemma input_m (y : H.verts) :
    Measurable fun a : (H.verts → RoughPin) × ℝ => (pulses B j.tree x j.marks a.1).force y a.2 :=
  ((roughIncident_inputs q.tree j.tree x (flags j.marks) (fun _ => B.U.force)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (B.U.force_int p).integrableOn)
    (fun _ => B.U.force_meas)).2.1 y)

lemma extend_m {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (f : X → ℝ → Z) (m : Measurable fun a : X × ℝ => f a.1 a.2) :
    Measurable fun a : (X × Y) × ℝ => f a.1.1 a.2 :=
  m.comp (show Measurable fun a : (X × Y) × ℝ => (a.1.1,a.2) from measurable_fst.fst.prodMk measurable_snd)

lemma current_m (y : H.verts) :
    Measurable fun a : Tape H × ℝ => (pulses B j.tree x j.marks a.1.1).force y a.2 := extend_m (Y:=PhasePoint) (fun p => (pulses B j.tree x j.marks p).force y) (j.input_m B y)

lemma phase_m (y : H.verts) : Measurable fun p => j.phase B L p y :=
  rough_pulse_phase_measurable q.tree j.tree x (fun p : Tape H => pulses B j.tree x j.marks p.1)
    (j.current_m B) L (B.zero) ∅ Prod.fst (fun p _ => p.2)
    (fun y => (measurable_pi_apply y).comp measurable_fst) (fun _ => measurable_snd) y

lemma path_m (y : H.verts) {t : ℝ} (ht : t ∈ B.interval) :
    Measurable fun p => j.path B L p y t :=
  L.pulse_flow_measurable (g:=fun p : Tape H => (pulses B j.tree x j.marks p.1).force y)
    (j.current_m B y) (fun p => (pulses B j.tree x j.marks p.1).integrable y)
    measurable_const measurable_const (fun _ => B.zero) (fun _ => ht) (j.phase_m B L y)

lemma path_c (p : Tape H) (y : H.verts) :
    ContinuousOn (j.path B L p y) (B.interval) :=
  (L.flow (B.zero) ((pulses B j.tree x j.marks p.1).integrable y)).continuousOn _

lemma path_speed (y : H.verts) (R : ℝ) :
    MeasurableSet {p | ∀ t ∈ B.interval, ‖(j.path B L p y t).2‖ ≤ R} := by
  let f (t : B.interval) (p : Tape H) := ENNReal.ofReal (‖(j.path B L p y t).2‖ - R)
  have hf (t : B.interval) : Measurable (f t) :=
    ((j.path_m B L y t.property).snd.norm.sub measurable_const).ennreal_ofReal
  have hf' (p : Tape H) : Continuous (fun t => f t p) :=
    ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp (j.path_c B L p y)).snd.norm.sub continuous_const)
  have h := measurable_iSup_of_lowerSemicontinuous hf (fun p => (hf' p).lowerSemicontinuous)
  have he : {p | ∀ t ∈ B.interval, ‖(j.path B L p y t).2‖ ≤ R} = {p | (⨆ t, f t) p ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq,iSup_apply,iSup_le_iff,Subtype.forall,f]
    simp only [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,sub_nonpos]
  rw [he]
  exact measurableSet_le h measurable_const

lemma global_m : MeasurableSet {p : Tape H | j.globalAt B L p.2 p.1} := by
  simp only [globalAt,roughGlobal,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun y => MeasurableSet.inter
    (((measurable_pi_apply y).comp measurable_fst) (safe_m ..)) ?_
  apply MeasurableSet.inter ((j.phase_m B L y) measurableSet_closedBall)
  simpa only [ofPred_forall,path,Kit.interval] using j.path_speed B L y (B.C)

end Desk

end
end NewtonI.Coarse

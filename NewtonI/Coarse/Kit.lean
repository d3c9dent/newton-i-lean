import NewtonI.Rough.Paper
import NewtonI.Predict.Paper
import NewtonI.Tree.Paper
import CoulombR3.Section3.CoarseTheorem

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

structure Kit where
  Tbar : ℝ
  T : ℝ
  R : ℝ
  C : ℝ
  M : ℝ
  D : ℝ
  U : Predict.System
  early : 0 < Tbar
  span : Tbar ≤ T
  radius : 0 < R
  bound : 1 ≤ C
  mass : 1 ≤ M
  density : 1 ≤ D

namespace Kit
abbrev interval (B : Kit) := Icc (-B.Tbar) B.T
lemma zero (B : Kit) : 0 ∈ B.interval :=
  ⟨neg_nonpos.mpr B.early.le,B.early.le.trans B.span⟩
lemma pos (B : Kit) : 0 < B.C := zero_lt_one.trans_le B.bound
end Kit

def mass (B : Kit) (p : RoughPin) :=
  ∫ r in B.interval, ‖B.U.force p r‖
def tail (B : Kit) (h : ℝ) (p : RoughPin) :=
  ∫ r in Kick.far B.Tbar B.T h p, ‖B.U.force p r‖

def admitted (B : Kit) (N : ℝ) := {p : RoughPin |
  p.1 ∈ Icc (-roughDelta N) B.T ∧
  ‖p.2.1‖ + ‖p.2.2‖ + mass B p ≤ B.C * B.U.speed p ∧
  (p.1 ∈ Icc (roughDelta N) (B.T-roughDelta N) →
    tail B (Predict.width N) p ≤ B.C*Predict.width N ∧
    B.U.speed p / B.C ≤ ‖roughKick (B.U.force) (Predict.width N) p‖ ∧
    B.U.speed p / B.C ≤ ‖roughKick (B.U.force) (-Predict.width N) p‖)}

lemma mass_m (B : Kit) : Measurable (mass B) :=
  ((B.U.force_meas).norm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc (-B.Tbar) B.T))).measurable

lemma tail_m (B : Kit) (h : ℝ) : Measurable (tail B h) := by
  let S := {x : RoughPin × ℝ | x.2 ∈ Kick.far B.Tbar B.T h x.1}
  have ms : MeasurableSet S := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (measurable_const (a:=h))
      (show Measurable (fun x : RoughPin × ℝ => |x.2-x.1.1|) by fun_prop))
  have m (p : RoughPin) : MeasurableSet (Kick.far B.Tbar B.T h p) :=
    ms.preimage ((measurable_const (a:=p)).prodMk measurable_id')
  have j : tail B h = fun p => ∫ y, S.indicator
      (fun z => ‖uncurry (B.U.force) z‖) (p,y) := by
    funext p
    rw [tail,←integral_indicator (m p)]
    congr 1
  rw [j]
  exact (((B.U.force_meas).norm.indicator ms).stronglyMeasurable.integral_prod_right').measurable

lemma admitted_m (B : Kit) (N : ℝ) : MeasurableSet (admitted B N) := by
  have k (d : ℝ) : MeasurableSet
      {p | B.U.speed p / B.C ≤ ‖roughKick (B.U.force) d p‖} :=
    measurableSet_le ((B.U.speed_meas).div_const B.C)
      (roughKick_measurable (B.U.force_meas) d).norm
  have l : MeasurableSet {p : RoughPin |
      ‖p.2.1‖ + ‖p.2.2‖ + mass B p ≤ B.C * B.U.speed p} :=
    measurableSet_le ((measurable_snd.fst.norm.add measurable_snd.snd.norm).add (mass_m B))
      (measurable_const.mul (B.U.speed_meas))
  simp only [admitted,imp_iff_not_or,ofPred_and,ofPred_or]
  exact ((measurable_fst measurableSet_Icc).inter (l.inter
    ((measurable_fst measurableSet_Icc).compl.union
      ((measurableSet_le (tail_m B (Predict.width N)) measurable_const).inter
        ((k _).inter (k _))))))

end
end NewtonI.Coarse

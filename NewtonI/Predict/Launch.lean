import NewtonI.Predict.Symmetry

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open CoulombR3.Section3.TreeVolume (pre)
variable {z : RoughPin} {P : System} {δ : ℝ}
namespace System

structure Launch (P : System) (z : RoughPin) : Prop where
  positive : 0 < P.energy z
  radius : P.stop z ≤ ‖(pre z).2.1‖

namespace Launch
variable (h : Launch P z)
include h

lemma high : P.speed z ^ 2 ≤ (P.shot z).E (P.anchor z) :=
  (P.speed_sq h.positive).trans_eq (P.mass_real h.radius).symm

lemma side (ht : t ∈ Icc 0 P.T) :
    P.speed z ≤ ‖z.2.2 + (2:ℝ) • (∫ u in P.anchor z..t, P.force z u)‖ := by
  rw [P.velocity_eq z ht]
  exact (P.shot z).velocity (P.time_mem z) h.high ht

lemma total :
    (∫ t, ‖P.force z t‖) ≤ (4*P.m/P.ρ)*P.speed z := by
  have y := (P.shot z).total (P.time_mem z) (P.speed_pos _) h.high
  have v := P.speed_pos z
  have r := P.floor
  simp only [force,norm_indicator_eq_indicator_norm,integral_indicator measurableSet_Icc]
  exact y.trans_eq (by rw [stop];field_simp)

lemma tail (hd : 0 < d) (small : ‖(pre z).2.1‖ ≤ P.speed z * (d/2)) :
    (∫ t in {t | d ≤ |t-P.anchor z|}, ‖P.force z t‖) ≤ 4*P.m/((P.speed z)^2*d) := by
  have y := (P.shot z).tails (P.time_mem z) (P.speed_pos _) h.high hd
    ((congrArg norm (P.starts z).1).le.trans small)
  simp only [force,norm_indicator_eq_indicator_norm,setIntegral_indicator measurableSet_Icc]
  rw [inter_comm]
  exact y

end Launch

end System

end
end NewtonI.Predict


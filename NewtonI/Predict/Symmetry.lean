import NewtonI.Predict.Input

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
variable (P)

lemma speed_spin (G : R3 →L[ℝ] R3) (h : ∀ x, ‖G x‖ = ‖x‖) (z : RoughPin) :
    P.speed (spin G z) = P.speed z := by
  have e : P.energy (spin G z) = P.energy z := by
    rw [energy,energy,spin_initial]
    simp only [Pair.energy,spin,h]
  unfold speed
  rw [e]

lemma force_spin (G : R3 →L[ℝ] R3) (h : ∀ x, ‖G x‖ = ‖x‖) (z : RoughPin) (t : ℝ) :
    P.force (spin G z) t = G (P.force z t) := by
  have s : P.stop (spin G z) = P.stop z := by rw [stop,stop,P.speed_spin G h]
  have r : (P.shot (spin G z)).x t = G ((P.shot z).x t) := by
    change (P.eval (P.stop (spin G z),(pre (spin G z)).2) (t-P.anchor z)).2.1 = _
    rw [s,spin_initial]
    exact congrArg (fun j : Aug => j.2.1)
      (P.eval_rotate G h (P.stop z,(pre z).2) (t-P.anchor z))
  by_cases ht : t ∈ Icc (0:ℝ) P.T
  · rw [force,force,indicator_of_mem ht,indicator_of_mem ht,Flight.kick,Flight.kick,r]
    simp only [core,s,h,map_smul,map_neg]
  simp [force,ht]

lemma flip (z : RoughPin) (t : ℝ) :
    P.force (z.1,-z.2.1,-z.2.2) t = -P.force z t :=
  P.force_spin (-ContinuousLinearMap.id ℝ R3) (fun x => norm_neg x) z t

lemma velocity_eq (z : RoughPin) (ht : t ∈ Icc 0 P.T) :
    z.2.2 + (2:ℝ) • (∫ r in P.anchor z..t, P.force z r) = (P.shot z).v t := by
  let L := P.shot z
  have d (t) (h : t ∈ Icc 0 P.T) :
      HasDerivWithinAt L.v ((2:ℝ) • L.kick t) (Icc 0 P.T) t := by
    rw [Flight.kick,smul_smul];exact L.dv _ h
  have e (r) (h : r ∈ Icc 0 P.T) :
      (2:ℝ) • (∫ t in (0:ℝ)..r, L.kick t) = L.v r - L.v 0 := by
    rw [←intervalIntegral.integral_smul]
    exact Pair.increment (v:= fun t => (2:ℝ) • L.kick t) d
      ((continuousOn_const (c:=(2:ℝ))).smul L.ck) h
  have a := P.time_mem z
  have f : (∫ r in P.anchor z..t, P.force z r) = ∫ r in P.anchor z..t, L.kick r :=
    intervalIntegral.integral_congr fun r hr => indicator_of_mem (uIcc_subset_Icc a ht hr) _
  have h₀ := (show (0:ℝ) ∈ Icc 0 P.T from ⟨le_rfl,P.time.le⟩)
  have u := intervalIntegral.integral_add_adjacent_intervals
    (L.ck.mono (uIcc_subset_Icc h₀ a)).intervalIntegrable
    (L.ck.mono (uIcc_subset_Icc a ht)).intervalIntegrable (μ:=volume)
  rw [f,eq_sub_of_add_eq' u,smul_sub,e _ ht,e _ a,←(P.starts z).2]
  change L.v _ + (L.v _ - _ - (L.v _ - _)) = L.v _
  abel

end System

end
end NewtonI.Predict

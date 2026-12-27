import NewtonI.Predict.Impulse
import CoulombR3.Section3.VolumeRate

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

def spin (G : R3 →L[ℝ] R3) (z : RoughPin) : RoughPin := (z.1,G z.2.1,G z.2.2)

lemma spin_initial (G : R3 →L[ℝ] R3) (z : RoughPin) : pre (spin G z) = spin G (pre z) := by
  simp [spin,pre,map_smul]

namespace System
variable (P)

def anchor (z : RoughPin) := min P.T (max z.1 0)
lemma time_mem (z : RoughPin) : P.anchor z ∈ Icc 0 P.T :=
  ⟨le_min P.time.le (le_max_right ..),min_le_left ..⟩
lemma anchor_eq (h : z.1 ≤ P.T) : P.anchor z = max z.1 0 :=
  min_eq_right (max_le h P.time.le)

def energy (z : RoughPin) := Pair.energy P.m (pre z).2.1 z.2.2
def speed (z : RoughPin) :=
  if 0 < P.energy z then min 1 (Real.sqrt (P.energy z)) else 1

lemma speed_pos (z : RoughPin) : 0 < P.speed z := by
  rw [speed];split
  next h => exact lt_min one_pos (Real.sqrt_pos.mpr h)
  exact one_pos

lemma speed_one (z : RoughPin) : P.speed z ≤ 1 := by
  unfold speed;split
  · exact min_le_left _ _
  exact le_rfl

lemma speed_sq (h : 0 < P.energy z) : P.speed z ^ 2 ≤ P.energy z := by
  have e : P.speed z ≤ Real.sqrt (P.energy z) := by rw [speed,ite_eq_left h]; exact min_le_right ..
  exact (pow_le_pow_left₀ (P.speed_pos _).le e 2).trans_eq (Real.sq_sqrt h.le)

def stop (z : RoughPin) := P.ρ / (P.speed z)^2
lemma stop_lower (z : RoughPin) : P.ρ ≤ P.stop z :=
  le_div_iff₀ (pow_pos (P.speed_pos _) _) |>.mpr (mul_le_of_le_one_right P.floor.le
    (pow_le_one₀ (P.speed_pos _).le (P.speed_one _)))

def shot (z : RoughPin) := P.launch (P.time_mem z) (P.stop_lower z) (pre z).2
lemma starts (z : RoughPin) :
    (P.shot z).x (P.anchor z) = (pre z).2.1 ∧ (P.shot z).v (P.anchor z) = z.2.2 := P.start _ _ _

def force (z : RoughPin) : ℝ → R3 :=
  (Icc 0 P.T).indicator (P.shot z).kick

lemma force_int (z : RoughPin) : Integrable (P.force z) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (P.shot z).ck.integrableOn_Icc

lemma force_negative (z : RoughPin) (h : t < 0) : P.force z t = 0 :=
  indicator_of_notMem (show t ∉ Icc 0 P.T from fun m => h.not_ge m.1) _

lemma mass_real (h : P.stop z ≤ ‖(pre z).2.1‖) :
    (P.shot z).E (P.anchor z) = P.energy z := by
  have a := P.starts z
  rw [(P.shot z).energy_real (a.1.symm ▸ h),a.1,a.2];rfl

lemma speed_meas : Measurable P.speed := by
  have m : Measurable P.energy := by unfold energy Pair.energy pre; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const m)
    (measurable_const.min m.sqrt) measurable_const

lemma stop_meas : Measurable P.stop :=
  measurable_const.div (P.speed_meas.pow_const 2)

lemma force_meas : Measurable (uncurry P.force) := by
  let f := fun j : RoughPin × ℝ => ((P.stop j.1,(pre j.1).2),j.2-P.anchor j.1)
  have m₁ : Measurable f := by
    have mm : Measurable P.anchor := by unfold anchor;fun_prop
    exact ((P.stop_meas.comp measurable_fst).prodMk (by unfold pre;fun_prop)).prodMk
      (measurable_snd.sub (mm.comp measurable_fst))
  have m₂ := (P.continuous_eval.measurable.comp m₁).snd.fst
  have k : Measurable (fun j : RoughPin × ℝ => (P.shot j.1).kick j.2) := by
    change Measurable (fun j => P.m • core (P.stop j.1) ((uncurry P.eval ∘ f) j).2.1)
    have h : Measurable (fun j : RoughPin × ℝ => P.stop j.1) := P.stop_meas.comp measurable_fst
    exact ((measurable_const (a:=P.m)).smul ((((h.max m₂.norm).pow_const 3).inv.smul m₂).neg))
  exact k.indicator (measurable_snd measurableSet_Icc)
end System

end
end NewtonI.Predict


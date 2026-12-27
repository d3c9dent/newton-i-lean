import NewtonI.Binary.Field
import NewtonI.Pair.Energy

/-! Construction, fixed-time continuity and phase-volume bound for the
binary comparison used to detect a first passage. -/
open MeasureTheory Set Function Filter
open scoped Topology ENNReal
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Binary
open Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

structure Setup where
  B : NewtonBackground
  S : ℝ
  R : ℝ
  hs : 0 < S
  hr : 0 < R

namespace Setup
variable (D : Setup) {t s : ℝ}

lemma zero : (0:ℝ) ∈ Icc 0 D.B.T := ⟨le_rfl,D.B.hT.le⟩

def flow : RoughIntegralFlow 0 D.B.T 0 (field D.B D.S D.R) :=
  RoughIntegralFlow.construct D.zero (L_nn _ D.hr) _
    (fun _ hz => (field_cont _ D.hr _ hz).integrableOn_Icc)
    (fun t _ => field_lip _ D.hs D.hr t)

def trace (x : Two) := D.flow.atPhase x
def atTime (t : ℝ) (x : Two) := D.trace x t

lemma initial (x) : D.trace x 0 = x := D.flow.initial D.zero x

theorem cont (x : Two) : ContinuousOn (D.trace x) (Icc 0 D.B.T) := D.flow.continuousOn x

theorem fixed_cont (h : t ∈ Icc 0 D.B.T) : Continuous (D.atTime t) := by
  let C := Real.exp (L D.B D.R * |t-0|)
  have hc : 0 ≤ C := (Real.exp_pos _).le
  have hl : LipschitzWith ⟨C,hc⟩ (D.atTime t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,mul_comm]
    exact D.flow.phase_lipschitz D.zero (L_nn _ D.hr)
      (fun _ hz => (field_cont _ D.hr _ hz).integrableOn_Icc)
      (fun t _ => field_lip _ D.hs D.hr t) x y t h
  exact hl.continuous

theorem derivative (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    HasDerivWithinAt (D.trace x) (field D.B D.S D.R t (D.trace x t))
      (Icc 0 D.B.T) t := by
  have : Fact (t ∈ Icc 0 D.B.T) := ⟨ht⟩
  have hc := field_cont D.B D.hr D.S (D.cont x)
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 D.B.T)
    (hc.mono (uIcc_subset_Icc D.zero ht) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add x).congr (fun r h => D.flow.equation x r h) (D.flow.equation x t ht)

theorem curve (x : Two) (ht : t ∈ Icc 0 D.B.T) :
    Volume.Curve t (field D.B D.S D.R) (D.trace x) := by
  have hs : Icc 0 t ⊆ Icc 0 D.B.T := Icc_subset_Icc_right ht.2
  exact ⟨fun r h => (D.derivative x (hs h)).mono hs,
    (field_cont _ D.hr _ (D.cont x)).mono hs,
    ⟨1,_,one_pos,L_nn _ D.hr,fun r _ y _ => field_lip _ D.hs D.hr r y _⟩⟩

theorem volume_le (ht : t ∈ Icc 0 D.B.T) (A : Set Two) :
    volume (D.atTime t ⁻¹' A) ≤ volume A :=
  phase_volume (force D.B D.S D.R) (force_meas _ D.hr _) ht.1
    (fun x hx => ⟨D.trace x,D.curve x ht,D.initial x,hx⟩)

theorem dx (x : Two) (ht : t ∈ Icc 0 D.B.T) (i : Fin 2) :
    HasDerivWithinAt (fun v => (D.trace x v i).1) (D.trace x t i).2 (Icc 0 D.B.T) t :=
  (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (D.derivative x ht) i)

theorem dv (x : Two) (ht : t ∈ Icc 0 D.B.T) (i : Fin 2) :
    HasDerivWithinAt (fun v => (D.trace x v i).2)
      (force D.B D.S D.R t (positions (D.trace x t)) i) (Icc 0 D.B.T) t :=
  (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (D.derivative x ht) i)

end Setup
end
end NewtonI.Binary

import CoulombR3.Section3.ResidenceFacts
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

variable {F : PulseProfile P e.left e.right}

def heightC (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) :=
  ((U.Cq / U.c)^2 + (2 / B.T) * (2 / U.c ^ 2) * U.R +
    (U.Cq * (1+Real.log U.Cq)^2) * (U.c^3)⁻¹ * (2+Real.log U.Cq)^2) / A

lemma heightC_pos (B : ExtendedBackground) (U : Pins.Calibration) (ap : 0 < A) :
    0 < heightC B U A := by
  have v := zero_lt_one.trans_le U.hq
  have y := zero_lt_one.trans_le U.hr
  unfold heightC
  positivity [B.hT,U.hc]

lemma measure_angle (h : U.peak B e = some F) :
    U.angle B e = 1/(P.N*F.p*e.initialScale^2) := by
  simp [Pins.Calibration.angle,Pins.Calibration.radiusAt,h,pulseTheta]

lemma angle_amplitude (h : U.peak B e = some F) :
    P.N*e.initialScale^2 * (U.angle B e)^2 = (P.N*F.p^2*e.initialScale^2)⁻¹ := by
  have f := (U.peak_fits h).1
  have n := P.hN
  have x := F.hQ
  have y := F.p_pos
  rw [measure_angle h,←f]
  field_simp

variable (h : Facts r B U A P)
include h
lemma Facts.upper (he : U.peak B e = some F) :
    Section3.weight B A e ≤ heightC B U A * Real.log P.N *
      (P.N*e.initialScale^2 * (U.angle B e)^2) := by
  obtain ⟨q,c,_,d,_,p,_⟩ := U.peak_fits he
  have z := F.totalWeight_upper B.hT h.ap h.hn (prefix_info h.pr.first).2.2.2 p
  unfold PulseProfile.qFactor PulseProfile.Wscale pulseAmp at z
  rw [angle_amplitude he]
  rw [q,c,d] at z
  exact z.trans_eq (by unfold heightC;ring)

lemma Facts.angle_lower (he : U.peak B e = some F)
    (l : NearAngle.Height r B U A θ n) :
    (P.N*F.p^2*e.initialScale^2)⁻¹ ≤ P.N^θ * Section3.weight B A e := by
  have z := l P h.pr e
  rw [← (physical h.pr.first).size,Real.rpow_neg P.hN.le,angle_amplitude he] at z
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos P.hN _)).mp z

end Residence

end
end CoulombR3.Section3.TwoChords

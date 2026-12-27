import CoulombR3.Section3.VolumeReference
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


variable {X Y H : ℝ} {f : RoughPin → ℝ≥0∞}

def slab (a T X Y : ℝ) := Icc (-a) T ×ˢ (FreePin.ball X ×ˢ FreePin.ball Y)
def InBox (f : RoughPin → ℝ≥0∞) (a T X Y H : ℝ) :=
  ∀ j, f j ≠ 0 → j ∈ slab a T X Y ∧ f j ≤ ENNReal.ofReal H

lemma slab_meas (a T X Y : ℝ) : MeasurableSet (slab a T X Y) :=
  measurableSet_Icc.prod (Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet)

lemma InBox.mass (b : InBox f a T X Y H) (xp : 0 ≤ X) (yp : 0 ≤ Y)
    (tp : 0 < T) (ap : 0 < a) (hp : 0 ≤ H) :
    volume.withDensity f univ ≤
    ENNReal.ofReal (H*((T+a)*((unitBallVolumeR3 * X^3)*(unitBallVolumeR3 * Y^3)))) := by
  have e : f ≤ (slab a T X Y).indicator (fun _ => ENNReal.ofReal H) := by
    intro j
    by_cases h : f j = 0
    · rw [h]; exact bot_le
    rw [indicator_of_mem (b j h).1]
    exact (b j h).2
  have z := unitBallVolumeR3_nonneg
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono e).trans_eq ?_
  rw [lintegral_indicator (slab_meas ..),setLIntegral_const,slab,
    Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3,
    Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,sub_neg_eq_add,FreePin.ball,FreePin.ball,
    ball_vol 0 xp,ball_vol 0 yp,ENNReal.ofReal_mul hp,
    ENNReal.ofReal_mul (by positivity : 0 ≤ T+a),
    ENNReal.ofReal_mul (by positivity : 0 ≤ unitBallVolumeR3 * X^3)]

lemma ref_ball (a T R X : ℝ) :
    FreePin.ref a T R (volume.restrict (FreePin.ball X)) =
      ((volume : Measure RoughPin).restrict (slab a T X R)).withDensity
        (fun p => ENNReal.ofReal ‖p.2.2‖⁻¹) := by
  unfold FreePin.ref roughPinVelocityLaw slab FreePin.ball
  rw [prod_withDensity_right (by fun_prop),prod_withDensity_right (by fun_prop),
    Measure.prod_restrict,Measure.prod_restrict,
    Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]

lemma InBox.rough (b : InBox f a T X Y H) (xp : 0 ≤ X) (yp : 0 ≤ Y)
    (hp : 0 ≤ H) (rp : 0 < R) (u : Y ≤ R) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      volume.withDensity f ≤ ENNReal.ofReal (H*Y*(unitBallVolumeR3 * X^3)) •
        FreePin.ref a T R m := by
  have t : (volume.restrict (FreePin.ball X)) univ ≤ ENNReal.ofReal (unitBallVolumeR3 * X^3) :=
    (Measure.restrict_apply_univ _).le.trans (ball_vol 0 xp).le
  apply normalize_ref rp (mul_nonneg hp yp) t
  rw [ref_ball]
  apply Measure.le_iff.mpr
  intro U h
  rw [smul_apply,smul_eq_mul,withDensity_apply _ h,withDensity_apply _ h,Measure.restrict_restrict h,
      ← lintegral_const_mul _ (by fun_prop),←lintegral_indicator h,
      ←lintegral_indicator (h.inter (slab_meas ..))]
  apply lintegral_mono_ae
  filter_upwards [zero_speed] with j pos
  by_cases l : j ∈ U
  · rw [indicator_of_mem l]
    by_cases y : f j = 0
    · rw [y]; exact bot_le
    obtain ⟨⟨a₁,x,v⟩,z⟩ := b j y
    have r : ‖j.2.2‖ ≤ Y := by simpa [FreePin.ball] using v
    have g : j ∈ U ∩ slab a T X R := ⟨l,a₁,x,by simpa [FreePin.ball] using r.trans u⟩
    rw [indicator_of_mem g,←ENNReal.ofReal_mul (by positivity)]
    exact z.trans (ENNReal.ofReal_le_ofReal
      ((le_mul_inv_iff₀ (norm_pos_iff.mpr pos)).mpr (mul_le_mul_of_nonneg_left r hp)))
  rw [indicator_of_notMem l]; exact bot_le

end
end CoulombR3.Section3.TreeVolume

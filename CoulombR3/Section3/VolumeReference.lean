import CoulombR3.Section3.VolumeBridge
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


open FreePin in
theorem normalize_ref {μ : Measure R3} {f : Measure RoughPin} {X D : ℝ}
    (r : 0 < R) (p : 0 ≤ D) (b : μ univ ≤ ENNReal.ofReal X)
    (h : f ≤ ENNReal.ofReal D • ref a T R μ) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      f ≤ ENNReal.ofReal (D*X) • ref a T R m := by
  obtain ⟨m,hm,he⟩ := FreePin.normalize μ (b.trans_lt ENNReal.ofReal_lt_top).ne
  let := hm
  let : IsFiniteMeasure (roughPinVelocityLaw R) := ⟨(roughPinVelocityLaw_total r).trans_lt
    ENNReal.ofReal_lt_top⟩
  have eq : ref a T R μ = μ univ • ref a T R m := by
    calc
      _ = ref a T R (μ univ • m) := congrArg (ref a T R) he
      _ = _ := by unfold ref; rw [Measure.prod_smul_left,Measure.prod_smul_right]
  rw [eq,smul_smul] at h
  refine ⟨m,hm,h.trans ?_⟩
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,ENNReal.ofReal_mul p]
  gcongr

def refCost (a T R : ℝ) := (T+a)*(257 * unitBallVolumeR3 * R^2)

lemma ref_mass (r : 0 < R) (ap : 0 < a) (tp : 0 < T)
    (m : Measure R3) [IsProbabilityMeasure m] :
    FreePin.ref a T R m univ ≤ ENNReal.ofReal (refCost a T R) := by
  let : IsFiniteMeasure (roughPinVelocityLaw R) := ⟨(roughPinVelocityLaw_total r).trans_lt
    ENNReal.ofReal_lt_top⟩
  rw [FreePin.ref,←univ_prod_univ,Measure.prod_prod,←univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_neg_eq_add,measure_univ,one_mul,refCost,ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right; exact roughPinVelocityLaw_total r

lemma ball_vol (x : R3) (h : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolumeR3 * r ^ 3) := by
  rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h' := volume_real_closedBall_R3 x h
  rw [measureReal_def] at h'
  rw [h', mul_comm]

lemma zero_speed : ∀ᵐ j : RoughPin ∂volume, j.2.2 ≠ 0 := by
  rw [Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards with t
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards with x
  simp [ae_iff]

lemma bridge_ae (N d R a T : ℝ) (hn : 3 ≤ N) :
    bridge N d R a T ≤ᵐ[volume] (FreePin.box a T (R+4)).indicator (fun j =>
      ENNReal.ofReal ((Real.log N * (boxScaleP0 N d + ‖j.2.1‖)^3 * ‖j.2.2‖)⁻¹)) := by
  filter_upwards [zero_speed] with j h
  have pn : 0 < N := by linarith
  have lp := log_pos_of_three_le hn
  have sp := boxScaleP0_pos (d:=d) pn
  have up := norm_pos_iff.mpr h
  by_cases b : j ∈ FreePin.box a T (R+4)
  · rw [bridge,ite_eq_left b,indicator_of_mem b]
    have z := reach_pos j
    have zz := reach_nn j
    have l : ‖j.2.2‖ ≤ bridgeScale N d R j.2 := le_max_left _ _
    gcongr
  simp [bridge,b]

end
end CoulombR3.Section3.TreeVolume

import NewtonI.Binary.Initial

/-! The exact Jacobian S⁶ in l:binaryvolume. We use two triangular
translations for the unscaled centre and relative phase. -/
open MeasureTheory Metric Set Function Filter
open scoped Topology ENNReal
open CoulombR3.Section1
namespace NewtonI.Binary
open Particles
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192

lemma phase_haar : (volume : Measure PhasePoint).IsAddHaarMeasure where
  map_add_left_eq_self z :=
    ((measurePreserving_add_left volume z.1).prod (measurePreserving_add_left volume z.2)).map_eq

lemma phase_preimage {S : ℝ} (hs : 0 < S) (W : Set PhasePoint) :
    volume ((fun z : PhasePoint => S⁻¹ • z) ⁻¹' W) = ENNReal.ofReal (S^6) * volume W := by
  have := phase_haar
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hs.ne')]
  have hd : Module.finrank ℝ PhasePoint = 6 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin]
  rw [hd,inv_pow,inv_inv,abs_of_nonneg (by positivity)]

lemma phase_ball {M : ℝ} (hm : 0 ≤ M) :
    volume (closedBall (0:PhasePoint) M) = ENNReal.ofReal ((Pair.ballC*M^3)^2) := by
  have he : closedBall (0:PhasePoint) M = closedBall (0:R3) M ×ˢ closedBall (0:R3) M := by
    ext z
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,mem_prod]
  have hp := Pair.ballC_pos
  rw [he]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,ColdMeanField.volume_closedBall_R3 _ hm,pow_two,
    ENNReal.ofReal_mul (show 0 ≤ Pair.ballC*M^3 by positivity)]
  rfl

def changeVars (x : Two) : PhasePoint × PhasePoint := (centre x,x 0 - x 1)
lemma changeVars_preserving : MeasurePreserving changeVars volume volume := by
  let μ := (volume : Measure PhasePoint)
  have h0 : MeasurePreserving (fun x : Two => (x 0,x 1)) volume (μ.prod μ) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have sw := Measure.measurePreserving_swap (μ:=μ) (ν:=μ)
  have sub : MeasurePreserving (fun p : PhasePoint × PhasePoint => (p.1,p.2-p.1))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g:=fun a b => b - a)
      (measurable_snd.sub measurable_fst) (Eventually.of_forall (fun a =>
        ((measurePreserving_sub_right volume a.1).prod
          (measurePreserving_sub_right volume a.2)).map_eq))
  have add : MeasurePreserving
      (fun p : PhasePoint × PhasePoint => (p.1,p.2+(1/2:ℝ) • p.1)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g:=fun a b => b + (1/2:ℝ) • a)
      (measurable_snd.add (measurable_fst.const_smul (1/2:ℝ))) (Eventually.of_forall (fun a =>
        ((measurePreserving_add_right volume ((1/2:ℝ) • a.1)).prod
          (measurePreserving_add_right volume ((1/2:ℝ) • a.2))).map_eq))
  have he : changeVars = fun x : Two => (x 1+(1/2:ℝ) • (x 0-x 1), x 0-x 1) := by
    funext x
    rw [changeVars,centre_eq]
    apply Prod.ext
    · change (1/2:ℝ) • (x 0 + x 1) = x 1 + (1/2:ℝ) • (x 0-x 1)
      module
    · rfl
  rw [he]
  exact sw.comp (add.comp (sw.comp (sub.comp (sw.comp h0))))

def box (S : ℝ) (C W : Set PhasePoint) : Set Two :=
  {x | centre x ∈ C ∧ relative S x ∈ W}

lemma box_preimage (S : ℝ) (C W : Set PhasePoint) :
    box S C W = changeVars ⁻¹' (C ×ˢ ((fun z => S⁻¹ • z) ⁻¹' W)) := rfl
lemma box_meas (S : ℝ) {C W : Set PhasePoint} (hc : MeasurableSet C) (hw : MeasurableSet W) :
    MeasurableSet (box S C W) :=
  changeVars_preserving.measurable (hc.prod ((measurable_id.const_smul S⁻¹) hw))

theorem box_volume {S : ℝ} (hs : 0 < S) {C W : Set PhasePoint}
    (hc : MeasurableSet C) (hw : MeasurableSet W) :
    volume (box S C W) = volume C * (ENNReal.ofReal (S^6) * volume W) := by
  have hm : MeasurableSet (C ×ˢ ((fun z : PhasePoint => S⁻¹ • z) ⁻¹' W)) := hc.prod ((measurable_id.const_smul S⁻¹) hw)
  rw [box_preimage,changeVars_preserving.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) (C ×ˢ ((fun z => S⁻¹ • z) ⁻¹' W)) = _
  rw [Measure.prod_prod,phase_preimage hs]

end
end NewtonI.Binary

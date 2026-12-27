import NewtonI.Energy.Barrier

/-! Potential variation from the phase transport equation. The
noncollision conclusion here is for two independent characteristics. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

lemma both_joint : Measurable (uncurry B.both) := by
  have hl : Measurable (fun p : ℝ × PairPoint => B.Φ p.1 p.2.1) :=
    B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.fst)
  have hr : Measurable (fun p : ℝ × PairPoint => B.Φ p.1 p.2.2) :=
    B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.snd)
  exact hl.prodMk hr

lemma pair_integral (t : ℝ) {f : PairPoint → ℝ} (hf : Measurable f) :
    (∫ z, f (B.both t z) ∂B.basePair) = ∫ z, f z ∂B.square t := by
  rw [← (B.send_pair t).map_eq,integral_map (B.send_pair t).measurable.aemeasurable
    hf.aestronglyMeasurable]

lemma rate_spaceTime (ht : t ∈ Icc 0 B.T) :
    spaceTime B.basePair t (fun u z => rate (B.both u z)) := by
  have hs : Icc 0 t ⊆ Icc 0 B.T := Icc_subset_Icc_right ht.2
  refine spaceTime_of_moments (C:=2*B.C0*B.kernelC) (rate_meas.comp B.both_joint) ?_ ?_
  · intro u hu
    exact ((B.send_pair u).integrable_comp (B.rate_int (hs hu)).1).mpr (B.rate_int (hs hu))
  · intro u hu
    change (∫ z, ‖rate (B.both u z)‖ ∂B.basePair) ≤ _
    exact
      (B.pair_integral u rate_meas.norm).trans_le (B.rate_bound (hs hu))

theorem independent_apart :
    ∀ᵐ z ∂B.basePair, ∀ u ∈ Icc 0 B.T, (B.Φ u z.1).1 ≠ (B.Φ u z.2).1 := by
  have hs := B.rate_spaceTime (right_mem_Icc.mpr B.hT.le)
  have ha := B.apart B.start_time
  rw [B.law_pair_zero] at ha
  unfold spaceTime at hs
  filter_upwards [ha,hs.prod_left_ae] with z hz hi
  exact (B.pair_work (right_mem_Icc.mpr B.hT.le) hz hi).1

theorem potential_change (ht : t ∈ Icc 0 B.T) :
    B.pot t - B.pot 0 = ∫ u in Icc 0 t, ∫ y, B.power u y ∂B.law u := by
  have ha := B.apart B.start_time
  have hi := (B.invDist_int B.start_time).integrable (by norm_num)
  rw [B.law_pair_zero] at ha hi
  have hb := ((B.send_pair t).integrable_comp invDist_meas.aestronglyMeasurable).mpr
    ((B.invDist_int ht).integrable (by norm_num))
  have he := mean_increment hi hb (B.rate_spaceTime ht) (by
    filter_upwards [ha] with z hz hi using (B.pair_work ht hz hi).2)
  simp only [comp_apply] at he
  rw [pot,pot,← mul_sub,B.law_pair_zero,← B.pair_integral t invDist_meas,he,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  dsimp only
  rw [B.pair_integral u rate_meas,B.rate_mean (Icc_subset_Icc_right ht.2 hu)]
  ring

end
end NewtonI.NewtonBackground

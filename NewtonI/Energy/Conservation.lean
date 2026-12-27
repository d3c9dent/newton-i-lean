import NewtonI.Energy.Observables

/-! Conservation of the signed energy of the attractive background. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

lemma work_time (z : PhasePoint) : ContinuousOn (fun u => B.work u z) (Icc 0 B.T) := by
  have hc : ContinuousOn (fun u => B.E u (B.Φ u z).1) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z)) (fun _ h => ⟨h,trivial⟩)
  exact ((B.hΦ_cont_vel z).inner (𝕜:=ℝ) hc).congr (fun u hu => B.work_eq hu z)

lemma work_spaceTime (ht : t ∈ Icc 0 B.T) : spaceTime B.seedLaw t B.work := by
  have hs : Icc 0 t ⊆ Icc 0 B.T := Icc_subset_Icc_right ht.2
  apply spaceTime_of_moments (C:=B.powerC) B.work_joint (fun _ hu => B.work_l1 (hs hu))
  intro u hu
  simpa using integral_mono_ae (B.work_l1 (hs hu)).norm (integrable_const B.powerC)
    (B.work_bound (hs hu))

lemma single_change (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    B.halfSpeed t z - B.halfSpeed 0 z = ∫ u in Icc 0 t, B.work u z := by
  have hs : Icc 0 t ⊆ Icc 0 B.T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun u => B.halfSpeed u z) (Icc 0 t) :=
    continuousOn_const.mul (((B.hΦ_cont_vel z).mono hs).norm.pow 2)
  refine ftc ht.1 hc ?_ (((B.work_time z).mono hs).integrableOn_Icc)
  intro u hu
  rw [B.work_eq (hs (Ioo_subset_Icc_self hu))]
  exact B.speedD ⟨hu.1,hu.2.trans_le ht.2⟩ z

theorem kinetic_change (ht : t ∈ Icc 0 B.T) :
    B.kin t-B.kin 0 = ∫ u in Icc 0 t, ∫ z, B.work u z ∂B.seedLaw := by
  rw [← B.half_mean,← B.half_mean 0]
  exact mean_increment (B.half_l1 B.start_time) (B.half_l1 ht) (B.work_spaceTime ht)
    (ae_of_all _ (fun z _ => B.single_change ht z))

theorem conservation (ht : t ∈ Icc 0 B.T) :
    B.kin t - B.pot t = B.kin 0 - B.pot 0 := by
  have h : B.kin t - B.kin 0 = B.pot t - B.pot 0 := by
    rw [B.kinetic_change ht,B.potential_change ht]
    exact setIntegral_congr_fun measurableSet_Icc (fun _ hu => B.work_mean (Icc_subset_Icc_right ht.2 hu))
  linarith only [h]

end
end NewtonI.NewtonBackground

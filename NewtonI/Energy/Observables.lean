import NewtonI.Energy.Potential

/-! Bounded kinetic and power observables evaluated at characteristic
images of the original labels. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

def accel := ((Icc (0:ℝ) B.T) ×ˢ (univ : Set R3)).piecewise (uncurry B.E) 0
def work (u : ℝ) (z : PhasePoint) := ⟪(B.Φ u z).2,B.accel (u,(B.Φ u z).1)⟫
def halfSpeed (u : ℝ) (z : PhasePoint) := speed (B.Φ u z)
def powerC := B.C0*B.Emax
def speedC := (1/2:ℝ)*B.C0^2
lemma powerC_nn : 0 ≤ B.powerC := mul_nonneg (zero_le_one.trans B.hC0) B.hEmax
lemma speedC_nn : 0 ≤ B.speedC := by unfold speedC; positivity

lemma accel_meas : Measurable B.accel :=
  B.hE_cont.measurable_piecewise continuous_zero.continuousOn (measurableSet_Icc.prod MeasurableSet.univ)
lemma work_joint : Measurable (uncurry B.work) :=
  B.hΦ_joint.snd.inner (B.accel_meas.comp (measurable_fst.prodMk B.hΦ_joint.fst))
lemma work_meas (t : ℝ) : Measurable (B.work t) :=
  B.work_joint.comp (measurable_const.prodMk measurable_id)
lemma half_meas (t : ℝ) : Measurable (B.halfSpeed t) := speed_meas.comp (B.hΦ_meas t)

lemma work_eq (ht : t ∈ Icc 0 B.T) (z : PhasePoint) : B.work t z = B.power t (B.Φ t z) := by
  rw [work,accel,Set.piecewise_eq_of_mem _ _ _ (show (t,(B.Φ t z).1) ∈ Icc (0:ℝ) B.T ×ˢ univ
    from ⟨ht,trivial⟩)]
  rfl

lemma power_meas (ht : t ∈ Icc 0 B.T) : Measurable (B.power t) := by
  have hc : Continuous (B.E t) := B.hE_cont.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  exact measurable_snd.inner (hc.measurable.comp measurable_fst)

lemma seed_velocity (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.seedLaw, ‖(B.Φ t z).2‖ ≤ B.C0 :=
  (B.send t).quasiMeasurePreserving.ae (B.law_velocity ht)
lemma work_bound (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.seedLaw, |B.work t z| ≤ B.powerC := by
  filter_upwards [B.seed_velocity ht] with z hz
  rw [B.work_eq ht]
  exact (norm_inner_le_norm (𝕜:=ℝ) (B.Φ t z).2 (B.E t (B.Φ t z).1)).trans
    (mul_le_mul hz (B.hE_bound t ht _) (norm_nonneg _) (zero_le_one.trans B.hC0))

lemma half_bound (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.seedLaw, |B.halfSpeed t z| ≤ B.speedC := by
  filter_upwards [B.seed_velocity ht] with z hz
  rw [halfSpeed,speed,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num)

lemma work_l2 (ht : t ∈ Icc 0 B.T) : MemLp (B.work t) 2 B.seedLaw :=
  MemLp.of_bound (B.work_meas t).aestronglyMeasurable B.powerC (B.work_bound ht)
lemma half_l2 (ht : t ∈ Icc 0 B.T) : MemLp (B.halfSpeed t) 2 B.seedLaw :=
  MemLp.of_bound (B.half_meas t).aestronglyMeasurable B.speedC (B.half_bound ht)

lemma work_l1 (ht : t ∈ Icc 0 B.T) : Integrable (B.work t) B.seedLaw :=
  (B.work_l2 ht).integrable (by norm_num)
lemma half_l1 (ht : t ∈ Icc 0 B.T) : Integrable (B.halfSpeed t) B.seedLaw :=
  (B.half_l2 ht).integrable (by norm_num)

lemma work_mean (ht : t ∈ Icc 0 B.T) :
    (∫ z, B.work t z ∂B.seedLaw) = ∫ z, B.power t z ∂B.law t := by
  simp_rw [B.work_eq ht]
  rw [law,integral_map (B.hΦ_meas t).aemeasurable (B.power_meas ht).aestronglyMeasurable]
lemma half_mean (t : ℝ) : (∫ z, B.halfSpeed t z ∂B.seedLaw) = B.kin t := by
  rw [kin,law,integral_map (B.hΦ_meas t).aemeasurable speed_meas.aestronglyMeasurable]; rfl

end
end NewtonI.NewtonBackground

import NewtonI.Energy.Pair

/-! The rate of change of inverse separation is the sum of the two
works, and both have the same mean under the independent pair law. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ}

lemma pair_v (ht : t ∈ Icc 0 B.T) :
    ∀ᵐ z ∂B.square t, ‖z.1.2‖ ≤ B.C0 ∧ ‖z.2.2‖ ≤ B.C0 := by
  have hl : MeasurePreserving Prod.fst (B.square t) (B.law t) :=
    ⟨measurable_fst,by simp [square]⟩
  have hr : MeasurePreserving Prod.snd (B.square t) (B.law t) :=
    ⟨measurable_snd,by simp [square]⟩
  exact (hl.quasiMeasurePreserving.ae (B.law_velocity ht)).and
    (hr.quasiMeasurePreserving.ae (B.law_velocity ht))

lemma part_int (ht : t ∈ Icc 0 B.T) : Integrable part (B.square t) := by
  apply ((B.field_int ht).norm.const_mul B.C0).mono' part_meas.aestronglyMeasurable
  filter_upwards [B.pair_v ht] with z hz
  exact (norm_inner_le_norm (𝕜:=ℝ) z.1.2 (field z)).trans
    (mul_le_mul_of_nonneg_right hz.1 (norm_nonneg _))

lemma rate_major (ht : t ∈ Icc 0 B.T) :
    ∀ᵐ z ∂B.square t, ‖rate z‖ ≤ 2*B.C0*‖field z‖ := by
  filter_upwards [B.pair_v ht] with z hz
  apply (norm_inner_le_norm (𝕜:=ℝ) (z.1.2-z.2.2) (field z)).trans
  exact mul_le_mul_of_nonneg_right (by linarith [hz.1,hz.2,norm_sub_le z.1.2 z.2.2]) (norm_nonneg _)

lemma rate_int (ht : t ∈ Icc 0 B.T) : Integrable rate (B.square t) :=
  ((B.field_int ht).norm.const_mul (2*B.C0)).mono' rate_meas.aestronglyMeasurable (B.rate_major ht)

lemma rate_bound (ht : t ∈ Icc 0 B.T) :
    (∫ z, ‖rate z‖ ∂B.square t) ≤ 2*B.C0*B.kernelC := by
  apply (integral_mono_ae (B.rate_int ht).norm ((B.field_int ht).norm.const_mul _)
    (B.rate_major ht)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (B.field_bound ht) (by linarith [B.hC0])

lemma part_mean (ht : t ∈ Icc 0 B.T) :
    (∫ z, part z ∂B.square t) = ∫ y, B.power t y ∂B.law t := by
  rw [square,integral_prod _ (B.part_int ht)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (∫ w, ⟪z.2,gravity (z.1-w.1)⟫ ∂B.law t) = _
  rw [integral_inner (B.gravity_int ht z.1),B.gravity_mean ht]; rfl

theorem rate_mean (ht : t ∈ Icc 0 B.T) :
    (∫ z, rate z ∂B.square t) = 2*(∫ y, B.power t y ∂B.law t) := by
  have hs : MeasurePreserving Prod.swap (B.square t) (B.square t) :=
    Measure.measurePreserving_swap
  have hi : Integrable (fun z => part z.swap) (B.square t) :=
    (hs.integrable_comp (B.part_int ht).1).mpr (B.part_int ht)
  simp_rw [rate_parts]
  rw [integral_add (B.part_int ht) hi]
  have he : (∫ z, part z.swap ∂B.square t) = ∫ z, part z ∂B.square t := integral_prod_swap _
  rw [he,B.part_mean ht,two_mul]

end
end NewtonI.NewtonBackground

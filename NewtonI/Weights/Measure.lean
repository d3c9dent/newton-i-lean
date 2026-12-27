import CoulombR3.Section2.PrefixMass

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

/-! Both kinds of time measure have the same support convention as the
Coulomb development. Reuse its definition and its exact mass formula. -/

structure Density (s d : ℝ) where
  init : ℝ
  f : ℝ → ℝ
  nn : 0 ≤ init
  cont : ContinuousOn f (Icc 0 s)
  nonneg : ∀ t ∈ Icc 0 s, 0 ≤ f t

namespace Density
variable {s d : ℝ} (D : Density s d)
abbrev μ := pulseTimeMeasure s d D.init D.f
abbrev mass := D.μ.real univ
abbrev pos := ∫ t in (0:ℝ)..s, D.f t
abbrev block (T N : ℝ) (l : ℕ) :=
  (if l = 1 then D.init else 0) + ∫ t in blockTrunc T N s l, D.f t

lemma nonatomic : NullSingletonClass D.μ := PrefixMass.null_pulse _ _ _ _
lemma end_time (hs : 0 ≤ s) : D.μ (Iic s)ᶜ = 0 := PrefixMass.pulse_end _ _ _ _ hs

lemma apply {E : Set ℝ} (hE : MeasurableSet E) (hd : 0 < d) :
    D.μ.real E = D.init / d * volume.real (E ∩ Icc (-d) 0) +
        ∫ t in E ∩ Ioc 0 s, D.f t := by
  rw [pulseTimeMeasure_real_apply hE D.nonneg D.cont,
    max_eq_left (div_nonneg D.nn hd.le)]

lemma total (hs : 0 ≤ s) (hd : 0 < d) : D.mass = D.init + D.pos :=
  pulseTimeMeasure_total hs hd D.nn D.cont D.nonneg

lemma finite : IsFiniteMeasure D.μ := by
  have hi : IntegrableOn D.f (Ioc 0 s) := D.cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] D.f :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => D.nonneg _ (Ioc_subset_Icc_self hx))
  constructor
  rw [μ,pulseTimeMeasure,add_apply,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Icc,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.ofReal_lt_top⟩

lemma positive (hs : 0 ≤ s) (hd : 0 < d) : D.μ.real (Ioc 0 s) = D.pos := by
  rw [D.apply measurableSet_Ioc hd,show Ioc 0 s ∩ Icc (-d) 0 = ∅ by ext; simp; grind,
    measureReal_empty,mul_zero,zero_add,inter_self,pos,intervalIntegral.integral_of_le hs]

lemma negative (hd : 0 < d) : D.μ.real (Icc (-d) 0) = D.init := by
  rw [D.apply measurableSet_Icc hd,show Icc (-d) 0 ∩ Ioc 0 s = ∅ by ext; simp; grind,
    setIntegral_empty,add_zero,inter_self,Real.volume_real_Icc,zero_sub,neg_neg,
    max_eq_left hd.le,div_mul_cancel₀ _ hd.ne']

lemma pos_nn (hs : 0 ≤ s) : 0 ≤ D.pos := intervalIntegral.integral_nonneg hs D.nonneg
lemma init_le (hs : 0 ≤ s) (hd : 0 < d) : D.init ≤ D.mass := by
  rw [D.total hs hd]; exact le_add_of_nonneg_right (D.pos_nn hs)
lemma pos_le (hs : 0 ≤ s) (hd : 0 < d) : D.pos ≤ D.mass := by
  rw [D.total hs hd]; exact le_add_of_nonneg_left D.nn

theorem total_blocks {T N : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hT : 0 < T) (hN : 3 ≤ N)
    (ht : s ≤ T) : (∑ l ∈ Finset.Icc 1 (blockCount N), D.block T N l) = D.mass := by
  rw [D.total hs hd,pos,intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc,
    setIntegral_Icc_eq_sum_blockTrunc hT hN hs ht D.cont]
  simp only [block,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_Icc,le_refl,
    one_le_blockCount hN,and_self,ite_true]
end Density

end
end NewtonI.Weights

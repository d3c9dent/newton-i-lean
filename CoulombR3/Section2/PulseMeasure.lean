import CoulombR3.Section2.PulseGeometry
import CoulombR3.Section1.BulkProof

/-! Time measures for an encounter, including the initial contribution
spread over the negative-time interval. -/

open Set MeasureTheory
open scoped BigOperators ENNReal Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Spread the initial mass uniformly on the negative-time interval and
use the given density on the positive-time prefix. -/
noncomputable def pulseTimeMeasure (s b₀ initial : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal (initial / b₀) • volume.restrict (Icc (-b₀) 0) +
    (volume.restrict (Ioc 0 s)).withDensity (fun t => ENNReal.ofReal (f t))

theorem pulseTimeMeasure_total {s b₀ initial : ℝ} {f : ℝ → ℝ}
    (hs : 0 ≤ s) (hb : 0 < b₀) (hi : 0 ≤ initial)
    (hf : ContinuousOn f (Icc 0 s)) (hfn : ∀ t ∈ Icc 0 s, 0 ≤ f t) :
    (pulseTimeMeasure s b₀ initial f).real univ = initial + ∫ t in (0 : ℝ)..s, f t := by
  have hint : IntervalIntegrable f volume 0 s := hf.intervalIntegrable_of_Icc hs
  have hI : 0 ≤ ∫ t in (0 : ℝ)..s, f t :=
    intervalIntegral.integral_nonneg hs hfn
  have hf' : Integrable f (volume.restrict (Ioc 0 s)) := hint.1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => hfn _ ⟨ht.1.le, ht.2⟩
  have hlin := ofReal_integral_eq_lintegral_ofReal hf' hpos
  rw [Measure.real, pulseTimeMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_neg_eq_add, zero_add,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← hlin, ← ENNReal.ofReal_mul (by positivity : 0 ≤ initial / b₀),
    div_mul_cancel₀ _ hb.ne', ← intervalIntegral.integral_of_le hs,
    ← ENNReal.ofReal_add hi hI, ENNReal.toReal_ofReal (add_nonneg hi hI)]

/-- The mass of a measurable window splits into its initial and
positive-time contributions. -/
theorem pulseTimeMeasure_real_apply {s b₀ initial : ℝ} {f : ℝ → ℝ}
    {E : Set ℝ} (hE : MeasurableSet E) (hfn : ∀ t ∈ Icc 0 s, 0 ≤ f t)
    (hf : ContinuousOn f (Icc 0 s)) :
    (pulseTimeMeasure s b₀ initial f).real E =
      (max (initial / b₀) 0) * volume.real (E ∩ Icc (-b₀) 0) +
        ∫ t in E ∩ Ioc 0 s, f t := by
  have hsub : E ∩ Ioc 0 s ⊆ Icc 0 s :=
    (inter_subset_right : E ∩ Ioc 0 s ⊆ _).trans Ioc_subset_Icc_self
  have hint : IntegrableOn f (E ∩ Ioc 0 s) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set hsub
  have hae : 0 ≤ᵐ[volume.restrict (E ∩ Ioc 0 s)] f :=
    (ae_restrict_mem (hE.inter measurableSet_Ioc)).mono fun t ht => hfn _ (hsub ht)
  have hn : volume (E ∩ Icc (-b₀) 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  rw [Measure.real, pulseTimeMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply hE, withDensity_apply _ hE, Measure.restrict_restrict hE,
    ← ofReal_integral_eq_lintegral_ofReal hint hae,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae), Measure.real]

end CoulombR3.Section2

namespace CoulombR3.Section1.GroupSystem
open CoulombR3.Section2
variable {k : ℕ} (P : GroupSystem k)

/-- Length of the initial time window in the manuscript. -/
noncomputable def pulseInitialWindow (i j : Fin k) (Tbar : ℝ) : ℝ :=
  min Tbar (P.r i j 0 / P.qScale i j 0)

/-- The unnormalized positive-time density of the weight. -/
noncomputable def pulseWeightDensity (i j : Fin k) (T : ℝ) (t : ℝ) : ℝ :=
  (blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ +
    (1 + |Real.log (P.qScale i j t)|) ^ 2 / (P.N * P.r i j t ^ 3 * P.qScale i j t)

/-- The physical encounter weight on the extended time interval. -/
noncomputable def pulseWeightMeasure (i j : Fin k) (T Tbar A₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((A₀ * Real.log P.N)⁻¹) •
    pulseTimeMeasure P.t₁ (P.pulseInitialWindow i j Tbar)
      (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ (P.pulseWeightDensity i j T)

/-- The measure in eq:Dstar, with its initial contribution at the same times
as the initial contribution to the weight. -/
noncomputable def pulseDStarMeasure (i j : Fin k) (Tbar : ℝ) : Measure ℝ :=
  pulseTimeMeasure P.t₁ (P.pulseInitialWindow i j Tbar)
    (P.N * P.r i j 0 ^ 2 * P.qScale i j 0)⁻¹ (fun t => (P.N * P.r i j t ^ 3)⁻¹)

theorem pulseWeight_total_formula (i j : Fin k) (h0 : P.t₀ = 0) (hsim : P.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t)
    {T A₀ : ℝ} (hT : 0 < T) (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) :
    P.totalWeight i j T A₀ = (A₀ * Real.log P.N)⁻¹ *
      ((P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ +
        (blockLen T P.N)⁻¹ * P.I_int i j (Icc (0 : ℝ) P.t₁) +
        P.W_int i j (Icc (0 : ℝ) P.t₁)) := by
  classical
  have hs0 : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hr : ContinuousOn (P.r i j) (Icc 0 P.t₁) := by
    have h := (P.hx_cont i).sub (P.hx_cont j)
    rw [h0] at h
    exact h.norm
  have hi_cont : ContinuousOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (hr.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hsep t ht).ne')
  have hw_cont := P.continuousOn_W_integrand h0 hsim hsep
  have hi : P.I_int i j (Icc (0 : ℝ) P.t₁) =
      ∑ l ∈ Finset.Icc 1 (blockCount P.N), P.I_int i j (blockTrunc T P.N P.t₁ l) := by
    unfold I_int
    rw [setIntegral_Icc_eq_sum_blockTrunc hT hN3 hs0 hsT hi_cont, Finset.mul_sum]
  have hw : P.W_int i j (Icc (0 : ℝ) P.t₁) =
      ∑ l ∈ Finset.Icc 1 (blockCount P.N), P.W_int i j (blockTrunc T P.N P.t₁ l) := by
    unfold W_int
    rw [setIntegral_Icc_eq_sum_blockTrunc hT hN3 hs0 hsT hw_cont, Finset.mul_sum]
  have hblock : 1 ∈ Finset.Icc 1 (blockCount P.N) := Finset.mem_Icc.mpr
    ⟨le_rfl, one_le_blockCount hN3⟩
  let initial := (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹
  have hinit : (∑ l ∈ Finset.Icc 1 (blockCount P.N), if l = 1 then initial else 0) = initial := by
    simp [hblock]
  change (∑ l ∈ Finset.Icc 1 (blockCount P.N), P.blockWeight i j T A₀ l) =
    (A₀ * Real.log P.N)⁻¹ * (initial + (blockLen T P.N)⁻¹ * _ + _)
  rw [hi, hw, ← hinit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
  simp only [blockWeight, ite_eq_right hl0, initial]


theorem pulseWeightDensity_continuousOn (i j : Fin k) (h0 : P.t₀ = 0) (hsim : P.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t) (T : ℝ) :
    ContinuousOn (P.pulseWeightDensity i j T) (Icc 0 P.t₁) := by
  have hr := ((P.hx_cont i).sub (P.hx_cont j)).norm
  rw [h0] at hr
  have hi : ContinuousOn (fun t => (P.N * P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.pow 2)).inv₀
      fun t ht => (mul_pos P.hN (pow_pos (hsep t ht) _)).ne'
  have hw := P.continuousOn_W_integrand h0 hsim hsep
  have he : P.pulseWeightDensity i j T = fun t =>
      (blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ +
        P.N⁻¹ * ((1 + |Real.log (P.qScale i j t)|) ^ 2 /
          (P.r i j t ^ 3 * P.qScale i j t)) := by
    funext t
    simp only [pulseWeightDensity, div_eq_mul_inv, mul_inv]
    ring
  rw [he]
  exact (continuousOn_const.mul hi).add (continuousOn_const.mul hw)

theorem pulseWeightDensity_nonneg (i j : Fin k) {s t T : ℝ}
    (ht : t ∈ Icc 0 s) (hsep : ∀ u ∈ Icc 0 s, 0 < P.r i j u)
    (hT : 0 < T) (hN3 : 3 ≤ P.N) :
    0 ≤ P.pulseWeightDensity i j T t := by
  have hp := P.hN
  have hr := hsep t ht
  have hq := P.qScale_pos_of_r_pos hr
  have hlen := blockLen_pos hT hN3
  unfold pulseWeightDensity
  positivity

/-- The positive-time density integrates to the sum of the two terms in
the unblocked weight. -/
theorem pulseWeightDensity_integral (i j : Fin k) (T : ℝ) (h0 : P.t₀ = 0) (hsim : P.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t) :
    (∫ t in (0 : ℝ)..P.t₁, P.pulseWeightDensity i j T t) =
      (blockLen T P.N)⁻¹ * P.I_int i j (Icc 0 P.t₁) + P.W_int i j (Icc 0 P.t₁) := by
  have hs0 : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hr := ((P.hx_cont i).sub (P.hx_cont j)).norm
  rw [h0] at hr
  have hi : ContinuousOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    (hr.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hsep t ht).ne')
  have hw := P.continuousOn_W_integrand h0 hsim hsep
  have hi' : IntegrableOn (fun t => (P.r i j t ^ 2)⁻¹) (Icc 0 P.t₁) :=
    hi.integrableOn_compact isCompact_Icc
  have hw' := hw.integrableOn_compact (μ := volume) isCompact_Icc
  rw [intervalIntegral.integral_of_le hs0, ← integral_Icc_eq_integral_Ioc]
  simp only [pulseWeightDensity, I_int, W_int, div_eq_mul_inv, mul_inv]
  have he (t : ℝ) : (blockLen T P.N)⁻¹ * (P.N⁻¹ * ((P.r i j t)⁻¹ ^ 2)) =
      ((blockLen T P.N)⁻¹ * P.N⁻¹) * (P.r i j t ^ 2)⁻¹ := by
    rw [inv_pow, mul_assoc]
  change (∫ t in Icc 0 P.t₁, (blockLen T P.N)⁻¹ *
    (P.N⁻¹ * (P.r i j t ^ 2)⁻¹) +
      (1 + |Real.log (P.qScale i j t)|) ^ 2 *
        (P.N⁻¹ * (P.r i j t ^ 3)⁻¹ * (P.qScale i j t)⁻¹)) = _
  have hrewrite : (fun t => (blockLen T P.N)⁻¹ * (P.N⁻¹ * (P.r i j t ^ 2)⁻¹) +
      (1 + |Real.log (P.qScale i j t)|) ^ 2 *
        (P.N⁻¹ * (P.r i j t ^ 3)⁻¹ * (P.qScale i j t)⁻¹)) =
      fun t => ((blockLen T P.N)⁻¹ * P.N⁻¹) * (P.r i j t ^ 2)⁻¹ +
        P.N⁻¹ * ((1 + |Real.log (P.qScale i j t)|) ^ 2 /
          (P.r i j t ^ 3 * P.qScale i j t)) := by
    funext t
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrewrite, integral_add (hi'.const_mul _) (hw'.const_mul _), integral_const_mul,
    integral_const_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The mass of the extended-time encounter measure is the original sum
of block weights. -/
theorem pulseWeightMeasure_real_univ (i j : Fin k) (h0 : P.t₀ = 0) (hsim : P.sim i j)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t)
    {T Tbar A₀ : ℝ} (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀)
    (hN3 : 3 ≤ P.N) (hsT : P.t₁ ≤ T) :
    (P.pulseWeightMeasure i j T Tbar A₀).real univ = P.totalWeight i j T A₀ := by
  have hs0 : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hr0 := hsep 0 ⟨le_rfl, hs0⟩
  have hq0 := P.qScale_pos_of_r_pos hr0
  have hb : 0 < P.pulseInitialWindow i j Tbar := lt_min hTbar (div_pos hr0 hq0)
  have hp := P.hN
  have hi : 0 ≤ (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ := by positivity
  have hscale := inv_nonneg.mpr (mul_nonneg hA₀.le (log_pos_of_three_le hN3).le)
  rw [Measure.real, pulseWeightMeasure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hscale, ← Measure.real,
    pulseTimeMeasure_total hs0 hb hi (P.pulseWeightDensity_continuousOn i j h0 hsim hsep T)
      (fun t ht => P.pulseWeightDensity_nonneg i j ht hsep hT hN3),
    P.pulseWeightDensity_integral i j T h0 hsim hsep,
    P.pulseWeight_total_formula i j h0 hsim hsep hT hN3 hsT]
  ring

/-- The total singular mass includes the initial mass with a single power of
the initial speed scale. -/
theorem pulseDStarMeasure_real_univ (i j : Fin k) (h0 : P.t₀ = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t)
    {Tbar : ℝ} (hTbar : 0 < Tbar) :
    (P.pulseDStarMeasure i j Tbar).real univ =
      (P.N * P.r i j 0 ^ 2 * P.qScale i j 0)⁻¹ + P.D_int i j (Icc 0 P.t₁) := by
  have hs0 : 0 ≤ P.t₁ := h0 ▸ P.ht
  have hr0 := hsep 0 ⟨le_rfl, hs0⟩
  have hq0 := P.qScale_pos_of_r_pos hr0
  have hb : 0 < P.pulseInitialWindow i j Tbar := lt_min hTbar (div_pos hr0 hq0)
  have hp := P.hN
  have hr := ((P.hx_cont i).sub (P.hx_cont j)).norm
  rw [h0] at hr
  have hf : ContinuousOn (fun t => (P.N * P.r i j t ^ 3)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.pow 3)).inv₀
      fun t ht => (mul_pos hp (pow_pos (hsep t ht) _)).ne'
  rw [pulseDStarMeasure, pulseTimeMeasure_total hs0 hb (by positivity) hf
    (fun t ht => by have := hsep t ht; positivity),
    intervalIntegral.integral_of_le hs0, ← integral_Icc_eq_integral_Ioc]
  simp only [D_int, mul_inv, integral_const_mul]

end CoulombR3.Section1.GroupSystem

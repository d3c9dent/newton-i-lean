import CoulombR3.Section2.PulseMeasure
import CoulombR3.Section2.FreePin
import CoulombR3.Section2.FanPresent
open MeasureTheory Set Filter
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 1500000

/-- Clamp outside the support to avoid any assumption on paths beyond the prefix. -/
def outreachSet {k : ℕ} (P : TestGroup k) (i j : Fin k) (b : ℝ) : Set ℝ :=
  {t | b < P.r i j (min (max t 0) P.t₁) * P.qScale i j (min (max t 0) P.t₁)}

theorem outreach (k₀ : ℕ) (L G C₀ M : ℝ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (hc : 0 < C₀) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k₀ → ∀ P : TestGroup k,
    P.L₀ = L → P.G = G → P.C₀ = C₀ → P.Emax = M →
    ∀ i j, P.sim i j → ∀ T a A b : ℝ, 0 < T → P.t₁ ≤ T → 0 < a → 0 < A → 0 < b →
    (P.pulseWeightMeasure i j T a A).real (outreachSet P i j b) ≤
      C * Real.log P.N ^ 3 / (A * P.N * b^2) := by
  obtain ⟨C,hC,H⟩ := TestGroup.rq_moment_integral_le k₀ L G C₀ M hl hg hc hm
  refine ⟨2+(C+1),by linarith,?_⟩
  intro k hk P hL hG hC₀ hM i j hij T a A b ht hst ha hA hb
  have hN := P.hN
  have hlog := log_pos_of_three_le P.hN3
  have hlog1 := one_lt_log_of_three_le P.hN3
  have hs : 0 ≤ P.t₁ := by rw [← P.ht₀]; exact P.ht
  have hJ : P.J = Icc 0 P.t₁ := by simp [GroupSystem.J,P.ht₀]
  have hr : ContinuousOn (P.r i j) P.J := ((P.hx_cont i).sub (P.hx_cont j)).norm
  have hq := P.qScale_continuousOn hij
  have hsep (t) (h : t ∈ Icc 0 P.t₁) : 0 < P.r i j t :=
    P.hsep i j hij.1 hij.2 t (by rw [P.ht₀]; exact h)
  let E := outreachSet P i j b
  have he : MeasurableSet E := by
    have cont : Continuous (fun t : ℝ => P.r i j (min (max t 0) P.t₁) * P.qScale i j (min (max t 0) P.t₁)) :=
      (hr.mul hq).comp_continuous (f := fun t : ℝ => min (max t 0) P.t₁) (by fun_prop)
        (fun t => by rw [hJ]; exact ⟨le_min (le_max_right ..) hs,min_le_right ..⟩)
    exact measurableSet_lt measurable_const cont.measurable
  have h0 := hsep 0 ⟨le_rfl,hs⟩
  have hq0 := P.qScale_pos hij (show (0:ℝ) ∈ P.J by rw [hJ]; exact ⟨le_rfl,hs⟩)
  let d := P.pulseInitialWindow i j a
  have hd : 0 < d := lt_min ha (div_pos h0 hq0)
  let I := (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹
  have hi : 0 < I := by unfold I; positivity
  have init : max (I / d) 0 * volume.real (E ∩ Icc (-d) 0) * b^2 ≤ 1 / P.N := by
    rw [max_eq_left (div_pos hi hd).le]
    by_cases h : b < P.r i j 0 * P.qScale i j 0
    · have hv : volume.real (E ∩ Icc (-d) 0) ≤ d := by
        apply (measureReal_mono inter_subset_right (measure_Icc_lt_top.ne)).trans
        simp [Real.volume_real_Icc,hd.le]
      calc
        _ ≤ I / d * d * (P.r i j 0 * P.qScale i j 0)^2 := by gcongr
        _ = _ := by unfold I; field_simp
    have empty : E ∩ Icc (-d) 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t h'
      exact h (by simpa [E,outreachSet,max_eq_right h'.2.2,min_eq_left hs] using h'.1)
    simp [empty,hN.le]
  let f := fun t => (1 + |Real.log (P.qScale i j t)|)^2 * (P.qScale i j t / P.r i j t)
  have hf : ContinuousOn f P.J := ((continuousOn_const.add
    ((hq.log fun t h => (P.qScale_pos hij h).ne').abs)).pow 2).mul
      (hq.div hr fun t h => (P.hsep i j hij.1 hij.2 t h).ne')
  have hf0 (t) (h : t ∈ P.J) : 0 ≤ f t := by
    have := P.qScale_pos hij h
    have hrt : 0 < P.r i j t := P.hsep i j hij.1 hij.2 t h
    unfold f
    positivity
  have hlen := blockLen_pos ht P.hN3
  let w := P.pulseWeightDensity i j T
  have hw := P.pulseWeightDensity_continuousOn i j P.ht₀ hij hsep T
  have wn (t) (h : t ∈ Icc 0 P.t₁) := P.pulseWeightDensity_nonneg i j h hsep ht P.hN3
  have hsub : E ∩ Ioc 0 P.t₁ ⊆ P.J := by rw [hJ]; exact inter_subset_right.trans Ioc_subset_Icc_self
  have pt (t) (h : t ∈ E ∩ Ioc 0 P.t₁) :
      w t * b^2 ≤ (blockLen T P.N)⁻¹ / P.N + f t / P.N := by
    have hp := hsub h
    have hrp : 0 < P.r i j t := P.hsep i j hij.1 hij.2 t hp
    have hqp := P.qScale_pos hij hp
    have h1 : P.qScale i j t ≤ 1 := min_le_left ..
    have hbt : b ≤ P.r i j t * P.qScale i j t := le_of_lt
      (by simpa [E,outreachSet,max_eq_left h.2.1.le,min_eq_left h.2.2] using h.1)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbt 2) (wn t (Ioc_subset_Icc_self h.2))).trans
    change ((blockLen T P.N)⁻¹ * (P.N * P.r i j t ^ 2)⁻¹ +
      (1 + |Real.log (P.qScale i j t)|)^2 / (P.N * P.r i j t ^ 3 * P.qScale i j t)) * _ ≤ _
    rw [add_mul]
    apply add_le_add
    · field_simp
      nlinarith
    · exact le_of_eq (by unfold f; field_simp)


  have hfi : IntegrableOn f P.J volume := hf.integrableOn_compact (by rw [hJ]; exact isCompact_Icc)
  have hgi : IntegrableOn (fun t => (blockLen T P.N)⁻¹ / P.N + f t / P.N) P.J :=
    (continuousOn_const.add (hf.div_const _)).integrableOn_compact (by rw [hJ]; exact isCompact_Icc)
  have pos : (∫ t in E ∩ Ioc 0 P.t₁, w t) * b^2 ≤
      (blockCount P.N : ℝ) / P.N + C * Real.log P.N ^ 4 / P.N := by
    rw [← integral_mul_const]
    apply (setIntegral_mono_on (((hw.integrableOn_compact isCompact_Icc).mono_set
      (show E ∩ Ioc 0 P.t₁ ⊆ Icc 0 P.t₁ from inter_subset_right.trans Ioc_subset_Icc_self)).mul_const _)
      (hgi.mono_set hsub) (he.inter measurableSet_Ioc) pt).trans
    apply (setIntegral_mono_set hgi (by
      filter_upwards [ae_restrict_mem (show MeasurableSet P.J by rw [hJ]; exact measurableSet_Icc)] with t h
      have := hf0 t h
      positivity) (Eventually.of_forall fun _ h => hsub h)).trans
    have hconst : IntegrableOn (fun _ : ℝ => (blockLen T P.N)⁻¹ / P.N) P.J :=
      continuousOn_const.integrableOn_compact (by rw [hJ]; exact isCompact_Icc)
    rw [integral_add hconst (hfi.div_const _),setIntegral_const,smul_eq_mul]
    apply add_le_add
    · rw [hJ,Real.volume_real_Icc,sub_zero,max_eq_left hs]
      apply le_trans (mul_le_mul_of_nonneg_right hst (by positivity))
      have := blockCount_pos P.hN3
      unfold blockLen
      field_simp
      exact le_rfl
    rw [integral_div]
    exact div_le_div_of_nonneg_right (H k hk P hL hG hC₀ hM i j hij) hN.le
  have hcount : 1 + (blockCount P.N : ℝ) ≤ 3 * Real.log P.N := by
    unfold blockCount
    linarith [Nat.ceil_lt_add_one hlog.le]
  rw [Measure.real,GroupSystem.pulseWeightMeasure,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),← Measure.real,pulseTimeMeasure_real_apply he wn hw,
      div_mul_eq_div_div,le_div_iff₀ (by positivity),mul_assoc,add_mul]
  apply le_trans _ (rq_moment_le_present_budget (C:=C) hA hlog1.le hN hcount)
  rw [one_div,add_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_assoc]
  exact add_le_add init pos
end CoulombR3.Section2



namespace CoulombR3.Section2.FreePin
open CoulombR3.Section1
variable {k : ℕ} (P : GroupSystem k) (i j : Fin k)

/-- Both free phase kernels are precisely N times the densities in pulseWeightMeasure. -/
theorem positive_eq (T t : ℝ) :
    P.N * P.pulseWeightDensity i j T t =
    (blockLen T P.N)⁻¹ * (P.r i j t ^ 2)⁻¹ + W P.N (P.r i j t) ‖P.vRel i j t‖ := by
  have h := P.hN
  unfold GroupSystem.pulseWeightDensity W q GroupSystem.qScale
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem initial_eq (a : ℝ) :
    P.N * ((P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ / P.pulseInitialWindow i j a) =
    initial a P.N (P.r i j 0) ‖P.vRel i j 0‖ := by
  have h := P.hN
  unfold initial GroupSystem.pulseInitialWindow b q GroupSystem.qScale
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem shear_phase (t : ℝ) (x v : R3) :
    (shear (t,x,v)).2.1 - t • (shear (t,x,v)).2.2 = x := add_sub_cancel_right .. 
end CoulombR3.Section2.FreePin




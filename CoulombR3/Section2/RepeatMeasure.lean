import CoulombR3.Section2.RepeatCases
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section
variable {n : ℕ} {P : GroupSystem n} (e : LocalEdge P)
    (h0 : P.t₀ = 0) {T A Tbar s : ℝ}

abbrev radius := P.r e.left e.right
include h0
theorem regular (hs : s ≤ P.t₁) : Regular s (radius e) := by
  have h := ((P.hx_cont e.left).sub (P.hx_cont e.right)).norm
  rw [h0] at h
  exact ⟨h.mono (Icc_subset_Icc_right hs),fun t ht =>
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by
      rw [h0]; exact Icc_subset_Icc_right hs ht)⟩

theorem mass_mono {B : Set ℝ} (sub : B ⊆ Icc 0 P.t₁) :
    mass P.N (radius e) B ≤ mass P.N (radius e) (Icc 0 P.t₁) := by
  have hr := regular e h0 le_rfl
  have hc : ContinuousOn (fun t => (P.N*radius e t^3)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.cont.pow 3)).inv₀ fun t ht =>
      (mul_pos P.hN (pow_pos (hr.pos t ht) 3)).ne'
  exact setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
      (fun t ht => by positivity [P.hN,hr.pos t ht]))) (Eventually.of_forall sub)

theorem mass_weak (ht : 0 < Tbar) :
    mass P.N (radius e) (Icc 0 P.t₁) ≤ (e.dStar Tbar).real univ := by
  have hr := regular e h0 le_rfl
  rw [LocalEdge.dStar,P.pulseDStarMeasure_real_univ _ _ h0 hr.pos ht]
  have h := hr.pos 0 ⟨le_rfl,h0 ▸ P.ht⟩
  have hq := P.qScale_pos_of_r_pos h
  apply le_add_of_nonneg_of_le (by positivity [P.hN,hq])
  simp only [mass,radius,GroupSystem.D_int,mul_inv,integral_const_mul,le_refl]

theorem mass_weight (hA : 0 < A) (hT : 0 < T) (hN : 3 ≤ P.N)
    {B E : Set ℝ} (hm : MeasurableSet E) (sub : B ⊆ Icc 0 P.t₁) (hbe : B ⊆ E) :
    mass P.N (radius e) B ≤ A * Real.log P.N * (e.omega T Tbar A).real E := by
  have hr := regular e h0 le_rfl
  have hf := P.pulseWeightDensity_continuousOn _ _ h0 e.property.2 hr.pos T
  have hl := Real.log_pos (show 1 < P.N by linarith)
  have ha := mul_pos hA hl
  rw [Measure.real,LocalEdge.omega,GroupSystem.pulseWeightMeasure,smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),← Measure.real,
    pulseTimeMeasure_real_apply hm (fun t ht => P.pulseWeightDensity_nonneg _ _ ht hr.pos hT hN) hf,
    ← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  have he : E ∩ Ioc 0 P.t₁ =ᵐ[volume] E ∩ Icc 0 P.t₁ := by
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := P.t₁)] with t ht
    exact and_congr_right fun _ => ht
  rw [setIntegral_congr_set he]
  have hc : ContinuousOn (fun t => (P.N*radius e t^3)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.cont.pow 3)).inv₀ fun t ht =>
      (mul_pos P.hN (pow_pos (hr.pos t ht) 3)).ne'
  refine le_trans (b := mass P.N (radius e) (E ∩ Icc 0 P.t₁))
    (setIntegral_mono_set ((hc.integrableOn_compact isCompact_Icc).mono_set inter_subset_right)
      ((ae_restrict_iff' (hm.inter measurableSet_Icc)).mpr (Eventually.of_forall
        (fun t ht => by positivity [P.hN,hr.pos t ht.2]))) (Eventually.of_forall (subset_inter hbe sub))) ?_
  apply setIntegral_mono_on ((hc.integrableOn_compact isCompact_Icc).mono_set inter_subset_right)
    ((hf.integrableOn_compact isCompact_Icc).mono_set inter_subset_right) (hm.inter measurableSet_Icc)
  intro t ht
  have hx : 0 < P.r e.left e.right t := hr.pos t ht.2
  have hq := P.qScale_pos_of_r_pos hx
  have hq1 : P.qScale e.left e.right t ≤ 1 := min_le_left _ _
  unfold GroupSystem.pulseWeightDensity radius
  apply le_add_of_nonneg_of_le (by positivity [P.hN,blockLen_pos hT hN])
  rw [inv_eq_one_div]
  change 1 / (P.N * P.r e.left e.right t ^ 3) ≤ (1 + |Real.log (P.qScale e.left e.right t)|)^2 /
    (P.N * P.r e.left e.right t ^ 3 * P.qScale e.left e.right t)
  exact div_le_div₀ (by positivity) (by nlinarith [abs_nonneg (Real.log (P.qScale e.left e.right t))])
    (by positivity [P.hN]) (mul_le_of_le_one_right (by positivity [P.hN]) hq1)

theorem impulse_le (hs : s ≤ P.t₁) :
    impulse P.N s (radius e) ≤ P.I_int e.left e.right (Icc 0 P.t₁) := by
  have hr := regular e h0 le_rfl
  have hc : ContinuousOn (fun t => (P.N*radius e t^2)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.cont.pow 2)).inv₀ fun t ht =>
      (mul_pos P.hN (pow_pos (hr.pos t ht) 2)).ne'
  refine le_trans (b := impulse P.N P.t₁ (radius e))
    (setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
        (fun t ht => by positivity [P.hN,hr.pos t ht]))) (Eventually.of_forall (Icc_subset_Icc_right hs))) ?_
  simp only [impulse,radius,GroupSystem.I_int,mul_inv,integral_const_mul,le_refl]

theorem cutoff (hs : s ≤ P.t₁) (hs1 : P.t₁ ≤ 1) {L : ℝ} (hL : 0 < L) :
    impulse P.N s (radius e) ≤ L * mass P.N (radius e) (Icc 0 P.t₁) + (P.N*L^2)⁻¹ := by
  have hr := regular e h0 le_rfl
  have hn := P.hN
  have hc (k : ℕ) : IntegrableOn (fun t => (P.N*radius e t^k)⁻¹) (Icc 0 P.t₁) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (continuousOn_const.mul (hr.cont.pow k)).inv₀ fun t ht =>
      (mul_pos hn (pow_pos (hr.pos t ht) k)).ne'
  refine (impulse_le e h0 hs).trans ?_
  have hh : P.I_int e.left e.right (Icc 0 P.t₁) = impulse P.N P.t₁ (radius e) := by
    simp only [impulse,radius,GroupSystem.I_int,mul_inv,integral_const_mul]
  rw [hh]
  let w := (P.N*L^2)⁻¹
  have hw : IntegrableOn (fun _ => w) (Icc (0:ℝ) P.t₁) := continuousOn_const.integrableOn_compact isCompact_Icc
  refine le_trans (setIntegral_mono_on (hc 2) (((hc 3).const_mul L).add hw) measurableSet_Icc ?_) ?_
  · intro t ht
    have hx := hr.pos t ht
    change (P.N*radius e t^2)⁻¹ ≤ L * (P.N*radius e t^3)⁻¹ + (P.N*L^2)⁻¹
    rcases le_total (radius e t) L with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      field_simp
      exact h
    · apply le_add_of_nonneg_of_le (by positivity)
      gcongr
  · simp only [Pi.add_apply]
    rw [integral_add ((hc 3).const_mul L) hw,integral_const_mul,setIntegral_const,
      Real.volume_real_Icc_of_le (show 0 ≤ P.t₁ from h0 ▸ P.ht),sub_zero,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by unfold w; positivity) hs1)
end
end CoulombR3.Section2.Repeat

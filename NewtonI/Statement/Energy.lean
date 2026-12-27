import NewtonI.Statement.Continuum
import NewtonI.Statement.Particles

/-! The continuum potential uses the spatial density and the factor one half. -/
open Set Filter Function MeasureTheory
open scoped Classical ContDiff ENNReal Topology
namespace NewtonI.Statement
open CoulombR3.Section1 Particles Transport VP.Picard
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3200
variable {T t ε c C d : ℝ} {n k : ℕ}

open Metric

def spatial (g : PhasePoint → ℝ) : Measure R3 :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ g x))

def kinLimit (g : PhasePoint → ℝ) := (1/2:ℝ) * ∫ z : PhasePoint, ‖z.2‖^2 * g z
def potLimit (g : PhasePoint → ℝ) :=
  (1/2:ℝ) * ∫ p : R3 × R3, ρ g p.1 * ρ g p.2 / ‖p.1-p.2‖

variable (B : NewtonBackground)

lemma velocity_int (h : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun v : R3 => B.f t (x,v)) := by
  have s : Integrable ((closedBall (0:R3) B.C0).indicator (fun _ => B.Cf)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine s.mono' ((B.hf_meas t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ ?_)
  intro v
  rw [Real.norm_of_nonneg (B.hf_nonneg _ h _)]
  by_cases m : v ∈ closedBall (0:R3) B.C0
  · rw [indicator_of_mem m]
    exact B.hf_bound _ h _
  · rw [indicator_of_notMem m]
    exact le_of_not_gt fun pos => m (mem_closedBall_zero_iff.mpr
      ((le_add_of_nonneg_left (norm_nonneg x)).trans (B.hf_support t h (x,v) pos.ne')))

lemma position_law (ht : t ∈ Icc 0 B.T) :
    MeasurePreserving Prod.fst (B.law t) (spatial (B.f t)) := by
  have a := (B.hf_meas t).ennreal_ofReal
  have e (g : R3 → ℝ≥0∞) (m : Measurable g) :
      (∫⁻ x, g x ∂(phaseDensity (B.f t)).map Prod.fst) =
        ∫⁻ x, ENNReal.ofReal (ρ (B.f t) x)*g x := by
    have a₁ : Measurable (fun z : PhasePoint => g z.1) := m.comp measurable_fst
    rw [lintegral_map m measurable_fst,phaseDensity,
      lintegral_withDensity_eq_lintegral_mul _ a a₁,
      Measure.volume_eq_prod R3 R3,lintegral_prod _ (a.mul a₁).aemeasurable]
    apply lintegral_congr
    intro x
    have b : Measurable (fun v : R3 => ENNReal.ofReal (B.f t (x,v))) :=
      a.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ v : R3, ENNReal.ofReal (B.f t (x,v)) * g x) = _
    rw [lintegral_mul_const _ b,ρ,ofReal_integral_eq_lintegral_ofReal (velocity_int B ht x)
      (Eventually.of_forall fun v => B.hf_nonneg t ht (x,v))]
  rw [B.law_eq ht]
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [← lintegral_indicator_one hs,e (s.indicator 1) (measurable_const.indicator hs),spatial,
    withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ s <;> simp [h]

lemma potential_limit (ht : t ∈ Icc 0 B.T) :
    Integrable (fun p : R3 × R3 => ρ (B.f t) p.1 * ρ (B.f t) p.2 / ‖p.1-p.2‖) ∧
    B.pot t = potLimit (B.f t) := by
  have l := position_law B ht
  have : IsProbabilityMeasure (spatial (B.f t)) := l.map_eq ▸
    (prob_image (μ:=B.law t) (measurable_fst (α:=R3) (β:=R3)))
  let g (q : R3 × R3) := ‖q.1-q.2‖⁻¹
  have m : Measurable g := by unfold g; fun_prop
  have u := l.prod l
  have hi : Integrable Energy.invDist (B.square t) := (B.invDist_int ht).integrable (by norm_num)
  have j := (u.integrable_comp m.aestronglyMeasurable).mp hi
  have e := integral_preserved u m
  let f (q : R3 × R3) := ρ (B.f t) q.1 * ρ (B.f t) q.2
  have c : Measurable (ρ (B.f t)) :=
    (B.hf_meas t).stronglyMeasurable.integral_prod_right'.measurable
  have mf : Measurable f := (c.comp measurable_fst).mul (c.comp measurable_snd)
  have p (x) : 0 ≤ ρ (B.f t) x := integral_nonneg (fun _ => B.hf_nonneg _ ht _)
  have nn (q) : 0 ≤ f q := mul_nonneg (p _) (p _)
  have v : (spatial (B.f t)).prod (spatial (B.f t)) =
      volume.withDensity (fun q => ENNReal.ofReal (f q)) := by
    rw [spatial,prod_withDensity c.ennreal_ofReal c.ennreal_ofReal,Measure.volume_eq_prod R3 R3]
    simp only [f,ENNReal.ofReal_mul (p _)]
  rw [v] at j e
  have b : ∀ᵐ q ∂volume, ENNReal.ofReal (f q) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have a := (integrable_withDensity_iff_integrable_smul' mf.ennreal_ofReal b).mp j
  rw [integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal b] at e
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul] at a e
  simp only [potLimit,div_eq_mul_inv]
  exact ⟨a,congrArg ((1/2:ℝ)*·) e⟩

lemma kinetic_limit (ht : t ∈ Icc 0 B.T) :
    B.kin t = kinLimit (B.f t) := by
  rw [B.kin_phase ht,kinLimit,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

end
end NewtonI.Statement

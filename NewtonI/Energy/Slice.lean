import NewtonI.Transport.Rate

/-! Time slices and their independent tensor squares. Distinct
characteristics are sampled independently only at time zero. -/
open Set Function MeasureTheory
open scoped Classical ENNReal RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

variable (B : NewtonBackground) {s t : ℝ}

def seedLaw := phaseDensity (B.f 0)
def law (t : ℝ) := B.seedLaw.map (B.Φ t)
def square (t : ℝ) := (B.law t).prod (B.law t)
def basePair := B.seedLaw.prod B.seedLaw
def both (t : ℝ) := Prod.map (B.Φ t) (B.Φ t)
lemma start_time : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
instance seed_prob : IsProbabilityMeasure B.seedLaw := B.hf_prob 0 B.start_time
instance law_prob (t) : IsProbabilityMeasure (B.law t) := prob_image (B.hΦ_meas t)
instance square_prob (t) : IsProbabilityMeasure (B.square t) := by unfold square; infer_instance
instance basePair_prob : IsProbabilityMeasure B.basePair := by unfold basePair; infer_instance
lemma law_eq (ht : t ∈ Icc 0 B.T) : B.law t = phaseDensity (B.f t) := B.hΦ_transport t ht
lemma law_zero : B.law 0 = B.seedLaw := B.law_eq B.start_time
lemma law_pair_zero : B.square 0 = B.basePair := by rw [square,law_zero]; rfl
lemma send (t) : MeasurePreserving (B.Φ t) B.seedLaw (B.law t) := ⟨B.hΦ_meas t,rfl⟩
lemma send_pair (t) : MeasurePreserving (B.both t) B.basePair (B.square t) :=
  (B.send t).prod (B.send t)

lemma integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : t ∈ Icc 0 B.T) (g : PhasePoint → E) :
    (∫ z, g z ∂B.law t) = ∫ z, B.f t z • g z := by
  rw [B.law_eq ht,phaseDensity,integral_withDensity_eq_integral_toReal_smul
    (B.hf_meas _).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (B.hf_nonneg t ht _)]

lemma int_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : t ∈ Icc 0 B.T) (g : PhasePoint → E) :
    Integrable g (B.law t) ↔ Integrable (fun z => B.f t z • g z) := by
  rw [B.law_eq ht,phaseDensity,integrable_withDensity_iff_integrable_smul'
    (B.hf_meas _).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (B.hf_nonneg t ht _)]

lemma density_int (ht : t ∈ Icc 0 B.T) : Integrable (B.f t) := by
  have h := (B.int_iff ht (fun _ => (1:ℝ))).mp (integrable_const _)
  simpa only [smul_eq_mul,mul_one] using h

lemma density_mean (ht : t ∈ Icc 0 B.T) : (∫ z, B.f t z) = 1 := by
  simpa only [smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul] using
    (B.integrate ht (fun _ => (1:ℝ))).symm

lemma law_positive (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.law t, 0 < B.f t z := by
  have hm : MeasurableSet {z | ¬ 0 < B.f t z} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) (B.hf_meas t)).compl
  rw [B.law_eq ht,ae_iff,phaseDensity,withDensity_apply _ hm,
    setLIntegral_eq_zero_iff hm (B.hf_meas t).ennreal_ofReal]
  exact ae_of_all _ fun z hz => ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)

lemma law_velocity (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.law t, ‖z.2‖ ≤ B.C0 := by
  filter_upwards [B.law_positive ht] with z hz
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (B.hf_support t ht z hz.ne')

lemma singleton_position (ht : t ∈ Icc 0 B.T) (x : R3) : B.law t {z | z.1 = x} = 0 := by
  rw [B.law_eq ht]
  apply withDensity_absolutelyContinuous volume _
  rw [show {z : PhasePoint | z.1 = x} = ({x} : Set R3) ×ˢ (univ : Set R3) by ext; simp]
  change (volume.prod volume) (({x} : Set R3) ×ˢ (univ : Set R3)) = 0
  simp [Measure.prod_prod]

lemma apart (ht : t ∈ Icc 0 B.T) : ∀ᵐ z ∂B.square t, z.1.1 ≠ z.2.1 := by
  change ∀ᵐ z ∂(B.law t).prod (B.law t), z.1.1 ≠ z.2.1
  have hm : MeasurableSet {z : PhasePoint × PhasePoint | z.2.1 = z.1.1} :=
    measurableSet_eq_fun measurable_snd.fst measurable_fst.fst
  have he : (B.law t).prod (B.law t) {z | z.2.1 = z.1.1} = 0 := by
    rw [Measure.prod_apply hm]
    have hh (x : PhasePoint) :
        B.law t (Prod.mk x ⁻¹' {z : PhasePoint × PhasePoint | z.2.1 = z.1.1}) = 0 :=
      B.singleton_position ht x.1
    simp_rw [hh]; simp
  simpa [ae_iff,eq_comm] using he

end
end NewtonI.NewtonBackground

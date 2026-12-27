import CoulombR3.Section3.VolumeRate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {P : GroupSystem n} {a l A s : ℝ} {τ : State n → ℝ} {B : ExtendedBackground}

def samplePin (i j : Fin n) (p : State n × ℝ) : RoughPin :=
  (p.2,motion p i - motion p j)

def density (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (i j : Fin n)
    (p : State n × ℝ) :=
  ENNReal.ofReal (n:ℝ)⁻¹ *
    rate n B.Tbar (blockLen B.T n) A (τ p.1) (samplePin i j p)

lemma samplePin_meas (p : 0 < (n:ℝ)) (i j : Fin n) : Measurable (samplePin i j) :=
  measurable_snd.prodMk (((measurable_pi_apply i).comp (motion_meas p)).sub
    ((measurable_pi_apply j).comp (motion_meas p)))

lemma density_meas (p : 0 < (n:ℝ)) (B : ExtendedBackground) (A : ℝ) (m : Measurable τ)
    (i j : Fin n) : Measurable (density B A τ i j) :=
  measurable_const.mul (rate_meas _ _ _ _ (samplePin_meas p i j) (m.comp measurable_fst))

lemma density_fin (B : ExtendedBackground) (A : ℝ) (τ : State n → ℝ) (i j : Fin n)
    (p : State n × ℝ) : density B A τ i j p ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rate_fin _ _ _ _ _ _)

def timeRate (s b₀ initial : ℝ) (f : ℝ → ℝ) :=
  (Icc (-b₀) 0).indicator (fun _ => ENNReal.ofReal (initial / b₀)) +
  (Ioc 0 s).indicator (fun t => ENNReal.ofReal (f t))

lemma timeLaw (s b₀ initial : ℝ) (f : ℝ → ℝ) :
    volume.withDensity (timeRate s b₀ initial f) = pulseTimeMeasure s b₀ initial f := by
  unfold timeRate pulseTimeMeasure
  rw [withDensity_add_left (measurable_const.indicator measurableSet_Icc),
      withDensity_indicator measurableSet_Icc,withDensity_const,withDensity_indicator measurableSet_Ioc]

def phaseDiff (P : GroupSystem n) (i j : Fin n) (t : ℝ) := history P t i - history P t j

lemma window_eq (P : GroupSystem n) (i j : Fin n) (a : ℝ) :
    band P.N a (phaseDiff P i j 0) = P.pulseInitialWindow i j a := rfl

lemma init_eq (P : GroupSystem n) (i j : Fin n) (a : ℝ) :
    P.N⁻¹ * start P.N a (phaseDiff P i j 0) =
    (P.N * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ / P.pulseInitialWindow i j a := by
  change P.N⁻¹ * (P.pulseInitialWindow i j a * P.r i j 0 ^ 2 * P.qScale i j 0 ^ 2)⁻¹ = _
  simp only [div_eq_mul_inv,mul_inv]; ring

lemma out_eq (P : GroupSystem n) (i j : Fin n) (T t : ℝ) :
    P.N⁻¹ * out P.N (blockLen T P.N) (phaseDiff P i j t) = P.pulseWeightDensity i j T t := by
  change P.N⁻¹ * ((blockLen T P.N)⁻¹ * (P.r i j t ^ 2)⁻¹ +
    (1 + |Real.log (P.qScale i j t)|) ^ 2 / (P.r i j t ^ 3 * P.qScale i j t)) = _
  simp only [GroupSystem.pulseWeightDensity,div_eq_mul_inv,mul_inv]; ring

theorem time_measure (h : Physical P) (u : P.t₁ ≤ 1) (B : ExtendedBackground)
    (A : ℝ) (e : τ (history P 0) = P.t₁) (i j : Fin n) :
    volume.withDensity (fun t => density B A τ i j (history P 0,t)) =
      P.pulseWeightMeasure i j B.T B.Tbar A := by
  rw [GroupSystem.pulseWeightMeasure,← timeLaw,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext t
  simp only [Pi.smul_apply,smul_eq_mul,timeRate,Pi.add_apply,indicator,density,samplePin,rate,
    factor,e,← h.size]
  rw [mul_left_comm, mul_add]
  congr 2
  · by_cases g : t ≤ 0
    · rw [motion_true h u _ (g.trans h.nn),max_eq_right g,← window_eq]
      change _ * (if t ∈ Icc (-band P.N B.Tbar (phaseDiff P i j 0)) 0 then
        ENNReal.ofReal (start P.N B.Tbar (phaseDiff P i j 0)) else 0) = _
      split <;> simp only [mul_zero,← ENNReal.ofReal_mul (inv_nonneg.mpr P.hN.le),init_eq,window_eq]
    · simp [mem_Icc,g]
  · split
    next m =>
      rw [motion_true h u t m.2,max_eq_left m.1.le,← ENNReal.ofReal_mul (inv_nonneg.mpr P.hN.le)]
      exact congrArg _ (out_eq P i j B.T t)
    simp

end
end CoulombR3.Section3.TreeVolume

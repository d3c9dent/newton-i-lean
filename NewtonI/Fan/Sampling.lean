import NewtonI.Bulk.Event
import NewtonI.PathIntegrals
import CoulombR3.Section2.FanCatalogExpectation

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

theorem pull_fan_left_endpoint_prob
    (B : NewtonBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (j : Fin N) (X X' : ℝ → R3) {t rpos rvel : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real {ω : Ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
      ‖X' t - S.U j t ω‖ ≤ rvel} ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by
  let Apos : Set R3 := Metric.closedBall (X t) rpos
  let Avel : Set R3 := Metric.closedBall (X' t) rvel
  let F : Set Ω := {ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
        ‖X' t - S.U j t ω‖ ≤ rvel}
  have hF_eq : F = (fun ω : Ω => (S.Y j t ω, S.U j t ω)) ⁻¹' (Apos ×ˢ Avel) := by
    ext ω
    simp [F, Apos, Avel, probeR, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hpair_meas : Measurable (fun ω : Ω => (S.Y j t ω, S.U j t ω)) :=
    (S.measurable_Y j t).prodMk (S.measurable_U j t)
  have hA_meas : MeasurableSet (Apos ×ˢ Avel) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hP_F : S.P F = phaseDensity (B.f t) (Apos ×ˢ Avel) := by
    rw [hF_eq, ← Measure.map_apply hpair_meas hA_meas, S.law_at_time j ht]
  have hdens := NewtonSample.phaseDensity_apply_le B ht hA_meas
  have hvol_ne_top : volume (Apos ×ˢ Avel) ≠ ⊤ := by
    change volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel) ≠ ⊤
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal_dens : (phaseDensity (B.f t)).real (Apos ×ˢ Avel) ≤
      (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top) hdens
  have hvol_real : (volume (Apos ×ˢ Avel)).toReal =
      (rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3)) := by
    change (volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel)).toReal = _
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hrpos, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hrvel]
  calc S.P.real F = (phaseDensity (B.f t)).real (Apos ×ˢ Avel) := by
        rw [measureReal_def, measureReal_def, hP_F]
    _ ≤ (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := hreal_dens
    _ = B.Cf * (volume (Apos ×ˢ Avel)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal B.hCf.le]
    _ = B.Cf * ((rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3))) := by
        rw [hvol_real]
    _ = B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by ring
theorem pull_fan_grid_probe_prob (B : NewtonBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NewtonSample B N Ω) (j : Fin N) (X X' : ℝ → R3)
    {n : ℕ} (t : Fin n → ℝ) {rpos rvel : ℝ}
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real (⋃ k : Fin n, {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ rpos ∧
        ‖X' (t k) - S.U j (t k) ω‖ ≤ rvel}) ≤
      (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3) := by
  let F : Fin n → Set Ω := fun k =>
    {ω | probeR X (fun u => S.Y j u ω) (t k) ≤ rpos ∧
      ‖X' (t k) - S.U j (t k) ω‖ ≤ rvel}
  have hF : ∀ k, S.P.real (F k) ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 :=
    fun k => pull_fan_left_endpoint_prob B S j X X' (ht k) hrpos hrvel
  have hunion := measureReal_iUnion_fintype_le (μ := S.P) F
  have hsum : ∑ k, S.P.real (F k) ≤
      ∑ k : Fin n, B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 :=
    Finset.sum_le_sum fun k _ => hF k
  have hconst : ∑ k : Fin n, B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 =
      (n : ℝ) * (B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hunion.trans (hsum.trans_eq hconst)
def pull_fanPhaseBall (B : NewtonBackground) (X X' : ℝ → R3) (t rpos rvel : ℝ) : Set PhasePoint :=
  {z | ‖X t - (B.Φ t z).1‖ ≤ rpos ∧ ‖X' t - (B.Φ t z).2‖ ≤ rvel}

lemma pull_fanPhaseBall_measurable (B : NewtonBackground) (X X' : ℝ → R3) (t rpos rvel : ℝ) :
    MeasurableSet (pull_fanPhaseBall B X X' t rpos rvel) := by
  have hpos : Measurable fun z : PhasePoint => ‖X t - (B.Φ t z).1‖ :=
    continuous_norm.measurable.comp (measurable_const.sub (measurable_fst.comp (B.hΦ_meas t)))
  have hvel : Measurable fun z : PhasePoint => ‖X' t - (B.Φ t z).2‖ :=
    continuous_norm.measurable.comp (measurable_const.sub (measurable_snd.comp (B.hΦ_meas t)))
  have hset : pull_fanPhaseBall B X X' t rpos rvel =
      {z | ‖X t - (B.Φ t z).1‖ ≤ rpos} ∩ {z | ‖X' t - (B.Φ t z).2‖ ≤ rvel} := by
    ext z
    simp [pull_fanPhaseBall]
  rw [hset]
  exact (measurableSet_le hpos measurable_const).inter (measurableSet_le hvel measurable_const)

end CoulombR3.Section2

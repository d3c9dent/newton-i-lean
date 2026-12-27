import NewtonI.Transport.Quantization

/-! Local six-dimensional mass of the reference marginal and of an
observable that retains a time slice of the reference path. -/
open Set Function MeasureTheory Metric
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Transport
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t r : ℝ} {n : ℕ}

def packing := B.Cf * Pair.ballC^2
def sizeFactor := (1+2*B.packing)⁻¹
lemma packing_pos : 0 < B.packing := by
  have := B.hCf
  have := Pair.ballC_pos
  unfold packing; positivity
lemma sizeFactor_pos : 0 < B.sizeFactor := by
  have := B.packing_pos
  unfold sizeFactor; positivity
lemma sizeFactor_le : B.packing*B.sizeFactor^6 ≤ 1/2 := by
  have h := B.packing_pos
  have hp := B.sizeFactor_pos
  have h₁ : B.sizeFactor ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h₂ := pow_le_of_le_one hp.le h₁ (show (6:ℕ) ≠ 0 by decide)
  have h₃ : (1+2*B.packing) * B.sizeFactor = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith

lemma phase_ball (ht : t ∈ Icc 0 B.T) (z : PhasePoint) (hr : 0 ≤ r) :
    (phaseDensity (B.f t)).real (closedBall z r) ≤ B.packing*r^6 := by
  have hp : MeasurePreserving (fun x => x - z) (volume : Measure PhasePoint) volume :=
    (measurePreserving_sub_right volume z.1).prod (measurePreserving_sub_right volume z.2)
  have he : closedBall z r = (fun x => x-z) ⁻¹' closedBall 0 r := by
    ext; simp [dist_eq_norm_sub]
  have hs : phaseDensity (B.f t) (closedBall z r) ≤ ENNReal.ofReal (B.packing*r^6) := by
    rw [phaseDensity,withDensity_apply _ measurableSet_closedBall]
    apply (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal B.Cf) measurableSet_closedBall
      (fun x _ => ENNReal.ofReal_le_ofReal (B.hf_bound _ ht x))).trans_eq
    rw [setLIntegral_const,he,hp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      Binary.phase_ball hr,← ENNReal.ofReal_mul B.hCf.le,packing]
    congr 1
    ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg B.packing_pos.le (by positivity)))

lemma small_ball (hn : 0 < n) (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    (phaseDensity (B.f t)).real (closedBall z (B.sizeFactor*width n)) ≤ 1/(2*(n:ℝ)) := by
  have hw := width_pos hn
  have hs := B.sizeFactor_pos
  apply (B.phase_ball ht _ (by positivity)).trans
  rw [mul_pow,le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))]
  calc
    _ = 2*(B.packing*B.sizeFactor^6)*(width n^6*n) := by ring
    _ ≤ 1 := by rw [width_six hn]; linarith [B.sizeFactor_le]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν]
theorem projected (hn : 0 < n) (ht : t ∈ Icc 0 B.T) {π : X → PhasePoint}
    (hp : LipschitzWith 1 π) (hm : ν.map π = phaseDensity (B.f t)) (z : X) :
    ν.real (closedBall z (B.sizeFactor*width n)) ≤ 1/(2*(n:ℝ)) := by
  apply le_trans _ (B.small_ball hn ht (π z))
  rw [← hm,map_measureReal_apply hp.continuous.measurable measurableSet_closedBall]
  refine measureReal_mono ?_
  intro y hy
  apply (hp.dist_le_mul y z).trans
  simpa using (mem_closedBall.mp hy)

end
end NewtonI.NewtonBackground

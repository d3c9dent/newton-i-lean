import CoulombR3.Section3.VolumeCube
import CoulombR3.Section3.VolumeSpread
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Type} [Fintype V] {s L : ℝ} {g : ℕ}

lemma phaseHaar : (volume : Measure PhasePoint).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _

lemma arrayHaar : (volume : Measure (Phases V)).IsAddHaarMeasure := by
  have h : ∀ _ : V, (volume : Measure PhasePoint).IsAddHaarMeasure := fun _ => phaseHaar
  rw [volume_pi]
  exact @Measure.pi.isAddHaarMeasure V (fun _ => PhasePoint) _ _
    (fun _ => volume) _ _ _ h _

def cubeFee (g : ℕ) (L : ℝ) := ENNReal.ofReal ((max 1 (4*L))^(6*g))

theorem cube_fee (p : 0 < s) (card : Fintype.card V ≤ g) (m : V → Cell)
    (z : Phases V) (L : ℝ) :
    volume (Metric.closedBall z (max 1 (4*L)*(s/4))) ≤ cubeFee g L * volume (cube s m) := by
  have := arrayHaar (V:=V)
  apply le_trans _ (mul_le_mul_right (measure_mono (ball_in_cube p m)) (cubeFee g L))
  have a : 1 ≤ max 1 (4*L) := le_max_left ..
  have b : 0 ≤ max 1 (4*L) := zero_le_one.trans a
  have w : Module.finrank ℝ (Phases V) ≤ 6*g := by
    simp only [Phases,Module.finrank_pi_fintype,PhasePoint,Module.finrank_prod,
      R3,finrank_euclideanSpace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  rw [Measure.addHaar_closedBall _ z (by positivity),
    Measure.addHaar_closedBall _ (middle s m) (by positivity),
    mul_pow,ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ a w)) _

/-- Cube lists and the inverse fibres need not be measurable functions of
one another. Within each list, pairwise control provides a single covering
ball. The constant is independent of the forest size. -/
theorem fibre_spread (p : 0 < s) (card : Fintype.card V ≤ g)
    (f h : Phases V → ℝ≥0∞) (R : Phases V → (V → Cell) → Prop)
    (assign : ∀ b, f b ≠ 0 → ∃ m, R b m)
    (dia : ∀ b b' m, R b m → R b' m → ‖b-b'‖ ≤ L*s)
    (dom : ∀ b m, R b m → ∀ y ∈ cube s m, f b ≤ h y) :
    (∫⁻ b, f b) ≤ cubeFee g L * ∫⁻ y, h y := by
  have ctr (m) : ∃ z : Phases V, ∀ b, R b m →
      b ∈ Metric.closedBall z (max 1 (4*L)*(s/4)) := by
    by_cases a : ∃ z, R z m
    · obtain ⟨z,r⟩ := a
      refine ⟨z,fun b q => ?_⟩
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (dia b z m q r).trans ((show L*s = (4*L)*(s/4) by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    exact ⟨0,fun b q => (a ⟨b,q⟩).elim⟩
  choose z hz using ctr
  refine spread (cubes s) (distinct_cubes s)
    (fun m => Metric.closedBall (z m) (max 1 (4*L)*(s/4)))
    (fun _ => measurableSet_closedBall) (fun m => cube_fee p card m _ _) ?_
  intro b u
  obtain ⟨m,a⟩ := assign b u
  exact ⟨m,hz m b a,dom b m a⟩

end
end CoulombR3.Section3.TreeVolume

import NewtonI.Transport.Balls

/-! Upper and lower estimates for path observables retaining a slice. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI
open Transport Particles
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3500

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {hn : 0 < n} {R : ℝ} {x : State n}
    {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

def AtScale (c C : ℝ) (n : ℕ) (P Q : Measure X) : Prop :=
  c * width n ≤ W₂ P Q ∧ W₂ P Q ≤ C * width n

namespace NewtonBackground
variable (B : NewtonBackground)
def low := B.sizeFactor/2
def high (R : ℝ) := Real.sqrt (2+2*B.pathLip^2*planConstant R)
lemma low_pos : 0 < B.low := half_pos B.sizeFactor_pos
lemma high_pos (hR : 1 ≤ R) : 0 < B.high R := by
  have hr : 0 < R := by linarith
  unfold high planConstant
  positivity

theorem observable (hR : 1 ≤ R) (hμ : μ = phaseDensity (B.f 0))
    (q : Joint (labels hn) μ) (hi : Integrable (initialCost x) q.P)
    (hb : (∫ z, initialCost x z ∂q.P) ≤ planConstant R * width n^2)
    (hx : B.labelMean hn x ≤ width n^2)
    {f : Path B.T → X} (hf : LipschitzWith 1 f) {π : X → PhasePoint} (hp : LipschitzWith 1 π)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (he : ∀ y, π (f (B.path y)) = B.Φ t y) :
    AtScale B.low (B.high R) n (empirical hn (f ∘ paths hn B.T x)) (μ.map (f ∘ B.path)) := by
  obtain ⟨g,hg,hc⟩ := observed q hi B hf
  have hm := hf.continuous.measurable.comp B.path_measurable
  have hi' : IsProbabilityMeasure (μ.map (f ∘ B.path)) := prob_image hm
  have hl : (μ.map (f ∘ B.path)).map π = phaseDensity (B.f t) := by
    rw [Measure.map_map hp.continuous.measurable hm,show π ∘ (f ∘ B.path) = B.Φ t from funext he,
      hμ,B.hΦ_transport t ht]
  have hw := width_pos hn
  have hr : 0 < R := by linarith
  constructor
  · rw [low,div_mul_eq_mul_div]
    exact atomic_lower hn _ (mul_nonneg B.sizeFactor_pos.le hw.le) (B.projected hn ht hp hl) g hg
  · apply le_of_sq_le_sq _ (mul_nonneg (B.high_pos hR).le hw.le)
    apply (upper g hg).trans
    rw [mul_pow,high,Real.sq_sqrt (by unfold planConstant; positivity)]
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B.pathLip^2)
    linarith only [hx,hc,hh]

lemma phase_project : LipschitzWith 1 (euclidean.symm : Phase → PhasePoint) :=
  LipschitzWith.of_dist_le_mul (fun u v => by simpa using inv_dist u v)

lemma eval_lip {T : ℝ} (s : Icc 0 T) : LipschitzWith 1 (fun p : Path T => p s) :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using ContinuousMap.dist_apply_le_dist s (f:=p) (g:=q)

lemma read_lip {T : ℝ} (s : Icc 0 T) : LipschitzWith 1 (fun p : Path T => euclidean.symm (p s)) := by
  simpa only [comp_def,one_mul] using phase_project.comp (eval_lip s)

end NewtonBackground
end
end NewtonI

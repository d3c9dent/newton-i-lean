import NewtonI.Laws.Markov

/-! Bounded continuous tests, with a cemetery point and a compactly
supported reference variable. Only the reference is confined to a compact
set. Actual paths and velocities need no deterministic bound. -/
open MeasureTheory Set Function Filter
open scoped Topology BoundedContinuousFunction
namespace NewtonI
noncomputable section
set_option maxHeartbeats 800000

instance opensKilled {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] : OpensMeasurableSpace (Killed X) := by
  apply opensMeasurableSpace_iff_forall_measurableSet.mpr
  intro s hs
  obtain ⟨hl,hr⟩ := isOpen_sum_iff.mp hs
  exact measurableSet_sum_iff.mpr ⟨hl.measurableSet,hr.measurableSet⟩

lemma compact_test {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y x < r → ‖g y - g x‖ ≤ δ := by
  have h := hK.uniformContinuousAt_of_continuousAt g (fun _ _ => hg.continuousAt)
    (Metric.dist_mem_uniformity hδ)
  obtain ⟨r,hr,he⟩ := Metric.uniformity_basis_dist.mem_iff.mp h
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have ht : dist (g x) (g y) < δ := he (a:=(x,y)) (by
    change dist x y < r
    rwa [dist_comm]) hx
  rw [← dist_eq_norm,dist_comm]
  exact ht.le

lemma integral_gap {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (φ : X →ᵇ ℝ) {A : Set Ω} (ha : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ᵐ x ∂μ, x ∉ A → ‖φ (f x) - φ (g x)‖ ≤ δ) :
    dist (∫ z, φ z ∂μ.map f) (∫ z, φ z ∂μ.map g) ≤ δ + (2*‖φ‖)*μ.real A := by
  have hφ := φ.continuous.measurable
  have hi (p : Ω → X) (hp : Measurable p) : Integrable (fun x => φ (p x)) μ :=
    (integrable_const ‖φ‖).mono' (hφ.comp hp).aestronglyMeasurable
      (Eventually.of_forall fun x => φ.norm_coe_le_norm _)
  rw [dist_eq_norm,integral_map hf.aemeasurable hφ.aestronglyMeasurable,
    integral_map hg.aemeasurable hφ.aestronglyMeasurable,← integral_sub (hi _ hf) (hi _ hg),
    ← integral_add_compl (f:=fun x => φ (f x) - φ (g x)) ha ((hi _ hf).sub (hi _ hg)),add_comm δ]
  apply (norm_add_le _ _).trans
  refine add_le_add (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ A) ?_)
    ((norm_setIntegral_le_of_norm_le_const_ae (C:=δ) (measure_lt_top _ Aᶜ) ?_).trans
      (mul_le_of_le_one_right hδ (prob_real_le μ Aᶜ)))
  · intro x _
    exact (norm_sub_le _ _).trans ((add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _)).trans_eq
      (two_mul _).symm)
  · filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ha.compl] with x hx hx'
    exact hx hx'

def intoLive {k : ℕ} {X : Type*} (p : Fin k → X) (i : Fin k) : Killed X :=
  Sum.inl (p i)

theorem intoLive_continuous {k : ℕ} {X : Type*} [TopologicalSpace X] :
    Continuous (intoLive (k:=k) (X:=X)) :=
  continuous_pi fun i => continuous_inl.comp (continuous_apply i)
theorem intoLive_measurable {k : ℕ} {X : Type*} [MeasurableSpace X] :
    Measurable (intoLive (k:=k) (X:=X)) :=
  Measurable.of_eval fun i => measurable_inl.comp (measurable_pi_apply i)

end
end NewtonI

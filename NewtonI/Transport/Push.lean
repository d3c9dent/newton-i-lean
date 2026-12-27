import NewtonI.Transport.Decode
import NewtonI.Transport.Lipschitz

/-! The same initial joint law transports every observable of the whole
path which is nonexpansive for the uniform distance. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Particles
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {hn : 0 < n} {μ : Measure PhasePoint}
    {x : State n}

lemma finite_integral {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Integrable f (labels hn) :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ i, ‖f i‖)
    (ae_of_all _ fun i => Finset.single_le_sum (f:=fun j => ‖f j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

lemma cost_meas : Measurable (cost (X:=X)) := (measurable_fst.dist measurable_snd).pow_const _

theorem image_plan (q : Joint (labels hn) μ) (hi : Integrable (initialCost x) q.P)
    (a : Fin n → X) {f : PhasePoint → X} (hf : Measurable f)
    (e : Fin n → ℝ) (L : ℝ) (h : ∀ i y, dist (a i) (f y) ≤ e i + L*‖x i-y‖) :
    ∃ g : Joint (empirical hn a) (μ.map f), Integrable cost g.P ∧
      (∫ z, cost z ∂g.P) ≤ 2*((∑ i, e i^2)/n) + 2*L^2*(∫ z, initialCost x z ∂q.P) := by
  let F (z : Fin n × PhasePoint) := (a z.1,f z.2)
  have hm : Measurable F := ((measurable_of_countable a).comp measurable_fst).prodMk
    (hf.comp measurable_snd)
  have ha : Integrable (fun z => e z.1^2) q.P :=
    (q.fst.integrable_comp (measurable_of_countable _).aestronglyMeasurable).mpr
      (finite_integral hn (fun i => e i^2))
  let H (z : Fin n × PhasePoint) := 2*e z.1^2 + 2*L^2*initialCost x z
  have hb (z : Fin n × PhasePoint) : cost (F z) ≤ H z := by
    apply (pow_le_pow_left₀ dist_nonneg (h z.1 z.2) 2).trans
    unfold H initialCost
    nlinarith only [sq_nonneg (e z.1 - L*‖x z.1-z.2‖)]
  have hh : Integrable H q.P := (ha.const_mul 2).add (hi.const_mul _)
  have hc : Integrable (cost ∘ F) q.P := by
    apply hh.mono' (cost_meas.comp hm).aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs,comp_apply,abs_of_nonneg (cost_nn _)]; exact hb z
  refine ⟨q.push (measurable_of_countable a) hf,?_,?_⟩
  · exact (integrable_map_measure cost_meas.aestronglyMeasurable hm.aemeasurable).mpr hc
  change (∫ z, cost z ∂q.P.map F) ≤ _
  rw [integral_map hm.aemeasurable cost_meas.aestronglyMeasurable]
  apply (integral_mono hc hh hb).trans_eq
  unfold H
  rw [integral_add (ha.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    q.int_left (measurable_of_countable (fun i => e i^2)),label_average]

theorem observed (q : Joint (labels hn) μ) (hi : Integrable (initialCost x) q.P)
    (B : NewtonBackground) {f : Path B.T → X} (hf : LipschitzWith 1 f) :
    ∃ g : Joint (empirical hn (f ∘ paths hn B.T x)) (μ.map (f ∘ B.path)),
      Integrable cost g.P ∧
      (∫ z, cost z ∂g.P) ≤ 2*B.labelMean hn x + 2*B.pathLip^2*(∫ z, initialCost x z ∂q.P) := by
  apply image_plan q hi _ (hf.continuous.measurable.comp B.path_measurable) (B.err hn x) B.pathLip
  intro i y
  apply (hf.dist_le_mul _ _).trans
  rw [NNReal.coe_one,one_mul]
  exact (dist_triangle _ (B.path (x i)) _).trans (add_le_add (B.dist_le_error hn x i) (B.path_dist _ _))

end
end NewtonI.Transport

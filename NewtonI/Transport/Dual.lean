import NewtonI.Transport.Tags
import NewtonI.Transport.Joint

/-! Existence of an inexpensive joint law on encoded data. The
optimal-transport duality comes from the ATG ColdMeanField library. -/
open Set Function MeasureTheory ColdMeanField
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Concentration
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

section Duality
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [ProperSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem dual_plan (z : X) {C δ : ℝ} (hδ : 0 < δ) (hμ : Integrable (fun x => dist x z) μ)
    (hν : Integrable (fun x => dist x z) ν)
    (h : ∀ f : X → ℝ, LipschitzWith 1 f → Integrable f μ → Integrable f ν →
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ C) :
    ∃ g : Joint μ ν, Integrable (fun p => dist p.1 p.2) g.P ∧
      (∫ p, dist p.1 p.2 ∂g.P) ≤ C + δ := by
  have h₁ : wasserstein1Transport μ ν < C + δ := by
    rw [← wasserstein1_eq_transport z hμ hν]
    apply lt_of_le_of_lt _ (lt_add_of_pos_right _ hδ)
    refine csSup_le (wasserstein1_set_nonempty μ ν) ?_
    rintro r ⟨f,hf,hu,hv,rfl⟩
    exact h f hf hu hv
  unfold wasserstein1Transport at h₁
  obtain ⟨_,⟨P,⟨h₁,h₂⟩,rfl⟩,h₃⟩ := exists_lt_of_csInf_lt
    (Set.Nonempty.image _ (show (transportCouplings μ ν).Nonempty from
      ⟨μ.prod ν, by simp, by simp⟩)) h₁
  let g : Joint μ ν := ⟨P,h₁,h₂⟩
  refine ⟨g,?_,h₃.le⟩
  have hl := (g.fst.integrable_comp hμ.1).mpr hμ
  have hr := (g.snd.integrable_comp hν.1).mpr hν
  apply (hl.add hr).mono' (measurable_fst.dist measurable_snd).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    simpa only [comp_apply,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm z p.2]
      using dist_triangle p.1 z p.2
end Duality

variable {J n : ℕ} {R : ℝ} {x : Fin n → PhasePoint}
    {μ : Measure PhasePoint} [IsProbabilityMeasure μ]
def lifted (μ : Measure PhasePoint) (R : ℝ) (J : ℕ) := μ.map (inject R J 0)
instance lifted_prob (R : ℝ) (J : ℕ) : IsProbabilityMeasure (lifted μ R J) :=
  (Measure.isProbabilityMeasure_map_iff (inject_meas R J 0).aemeasurable).mpr inferInstance

lemma untag {φ : Space J → ℝ} (hφ : LipschitzWith 1 φ) (hi : Integrable φ (lifted μ R J))
    (hR : 1 ≤ R) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    (∫ z, test R φ J z ∂μ) ≤ (∫ u, φ u ∂lifted μ R J) + w J*R := by
  have h₁ : Integrable (fun y => φ (inject R J 0 y)) μ := hi.comp_measurable (inject_meas R J 0)
  rw [lifted,integral_map (inject_meas R J 0).aemeasurable hφ.continuous.aestronglyMeasurable]
  have h₂ : (∫ z, test R φ J z ∂μ) ≤ ∫ z, φ (inject R J 0 z)+w J*R ∂μ := by
    apply integral_mono_ae (test_int μ R hφ _) (h₁.add (integrable_const _))
    filter_upwards [hμ] with z hz
    have hd := residue hR (by simpa using (w_pos J).le : |(0:ℝ)| ≤ w J) hz
    have hh := hφ.dist_le_mul (inject R J 0 z) (front R J J z)
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at hh
    change φ (front R J J z) ≤ φ (inject R J 0 z)+w J*R
    linarith [(abs_le.mp (hh.trans hd)).1]
  simpa only [integral_add h₁ (integrable_const _),integral_const,probReal_univ,one_smul] using h₂

theorem encoded (hn : 0 < n) (hR : 1 ≤ R) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (J : ℕ) :
    ∃ g : Joint (empirical hn (tagged R J x)) (lifted μ R J),
      Integrable (fun p => dist p.1 p.2) g.P ∧
      (∫ p, dist p.1 p.2 ∂g.P) ≤ Z μ R J x + 2*(w J*R) + w J := by
  apply dual_plan 0 (w_pos J)
  · apply Integrable.of_bound (measurable_id.dist measurable_const).aestronglyMeasurable R
    filter_upwards [empirical_ae hn (tagged R J x)] with u hu
    obtain ⟨i,rfl⟩ := hu
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_zero_right]
    exact inject_bounded hR (hx i) J (tag_small J i)
  · apply Integrable.of_bound (measurable_id.dist measurable_const).aestronglyMeasurable R
    rw [lifted,ae_map_iff (inject_meas R J 0).aemeasurable
      (measurableSet_le (measurable_id.dist measurable_const).norm measurable_const)]
    filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_zero_right]
    exact inject_bounded hR hy J (by simpa using (w_pos J).le)
  intro φ hφ _ hi
  have h₁ := (abs_le.mp (test_bias μ x hn R hφ J)).2
  unfold bias at h₁
  linarith only [h₁,(abs_le.mp (tag_average hn hR hx hφ)).2,untag hφ hi hR hμ]

end
end NewtonI.Transport

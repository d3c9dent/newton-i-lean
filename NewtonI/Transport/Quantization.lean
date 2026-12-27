import NewtonI.Transport.Push
import NewtonI.Binary.Coordinates

/-! Quantization lower bound for every n-atomic approximation. There
is no assumption that the label positions are distinct. -/
open Set Function MeasureTheory Metric
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI.Transport
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {r : ℝ} {ν : Measure X} [IsProbabilityMeasure ν]

theorem far_mass (hn : 0 < n) (x : Fin n → X) (hr : 0 ≤ r)
    (h : ∀ z, ν.real (closedBall z r) ≤ 1/(2*(n:ℝ)))
    (g : Joint (empirical hn x) ν) :
    1/2 ≤ g.P.real {z | r^2 ≤ cost z} := by
  let A := ⋃ i, closedBall (x i) r
  have hm : MeasurableSet A := MeasurableSet.iUnion (fun _ => measurableSet_closedBall)
  have h₁ : ν.real A ≤ 1/2 := by
    apply (measureReal_iUnion_fintype_le _).trans
    apply (Finset.sum_le_sum (fun i _ => h (x i))).trans_eq
    simp; field_simp
  have h₂ : 1/2 ≤ g.P.real (Prod.snd ⁻¹' Aᶜ) := by
    rw [← map_measureReal_apply measurable_snd hm.compl,g.right,measureReal_compl hm,probReal_univ]
    linarith
  apply h₂.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [g.ae_left (empirical_ae hn x)] with z hz
  intro h'
  obtain ⟨i,hi⟩ := hz
  have hd : r < dist z.1 z.2 := by
    by_contra! hd
    apply h'
    exact mem_iUnion.mpr ⟨i,by rw [mem_closedBall,hi,dist_comm]; exact hd⟩
  exact pow_le_pow_left₀ hr hd.le 2

theorem atomic_lower (hn : 0 < n) (x : Fin n → X) (hr : 0 ≤ r)
    (h : ∀ z, ν.real (closedBall z r) ≤ 1/(2*(n:ℝ)))
    (g : Joint (empirical hn x) ν) (hi : Integrable cost g.P) :
    r/2 ≤ W₂ (empirical hn x) ν := by
  apply lower g hi
  intro q hq
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ cost_nn) hq (r^2))
  have hh := mul_le_mul_of_nonneg_left (far_mass hn x hr h q) (sq_nonneg r)
  linarith only [hh,sq_nonneg r]

lemma max_le_euclidean (x : PhasePoint) : ‖x‖ ≤ ‖euclidean x‖ := by
  rw [Prod.norm_def]
  apply max_le <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;> rw [norm_euclidean_sq]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma inv_dist (x y : Phase) : dist (euclidean.symm x) (euclidean.symm y) ≤ dist x y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using max_le_euclidean (euclidean.symm (x-y))

end
end NewtonI.Transport

import ColdMeanField.Section2.CompactTransportDuality
import Mathlib.MeasureTheory.Measure.Sub

/-! # Kantorovich–Rubinstein duality for proper metric spaces -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ColdMeanField

section

variable {X : Type*} [MeasurableSpace X]

private noncomputable def compactProbability (μ : Measure X) (K : Set X) : Measure X :=
  (μ K)⁻¹ • μ.restrict K

private theorem compactProbability_probability {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} (hK : μ K ≠ 0) : IsProbabilityMeasure (compactProbability μ K) := by
  constructor
  rw [compactProbability, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hK (measure_ne_top _ _)]

private theorem compactProbability_supported (μ : Measure X) {K : Set X} (hK : MeasurableSet K) :
    ∀ᵐ x ∂compactProbability μ K, x ∈ K := by
  rw [ae_iff]
  change compactProbability μ K Kᶜ = 0
  rw [compactProbability, smul_apply, Measure.restrict_apply hK.compl, inter_comm, inter_compl_self,
    measure_empty, smul_zero]

private theorem scaled_compactProbability_le {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Set X} {q : ℝ≥0∞} (hq : q ≤ μ K) :
    q • compactProbability μ K ≤ μ := by
  rcases eq_or_ne (μ K) 0 with h | h
  · have hq₀ := le_antisymm (hq.trans h.le) bot_le
    rw [hq₀, zero_smul]
    intro S
    simp
  have hcoef : q * (μ K)⁻¹ ≤ 1 :=
    (mul_le_mul_left hq _).trans_eq (ENNReal.mul_inv_cancel h (measure_ne_top _ _))
  rw [compactProbability, smul_smul]
  intro S
  rw [smul_apply, smul_eq_mul]
  calc
    _ ≤ 1 * (μ.restrict K) S := mul_le_mul_left hcoef _
    _ ≤ μ S := by simpa using (Measure.restrict_le_self : μ.restrict K ≤ μ) S

variable [MetricSpace X]

private theorem residual_firstMoment_le {μ : Measure X} [IsProbabilityMeasure μ] (z : X)
    (hd : Integrable (fun x => dist x z) μ) {K : Set X} (hK : MeasurableSet K)
    {q : ℝ≥0∞} (hq : q ≤ μ K) (hq₀ : q ≠ 0) :
    (∫ x, dist x z ∂(μ - q • compactProbability μ K)) ≤
      (∫ x in Kᶜ, dist x z ∂μ) + (1 - q.toReal) * ∫ x, dist x z ∂μ := by
  let d (x : X) := dist x z
  let P := compactProbability μ K
  have hsc := scaled_compactProbability_le hq
  have hmass : μ K ≠ 0 := fun h => hq₀ (le_antisymm (hq.trans h.le) bot_le)
  have : IsProbabilityMeasure P := compactProbability_probability hmass
  have : IsFiniteMeasure (q • P) := isFiniteMeasure_of_le _ hsc
  have hsum := Measure.sub_add_cancel_of_le (ν := q • P) hsc
  have hres : μ - q • P ≤ μ := Measure.sub_le
  have hi := integral_add_measure (hd.mono_measure hres) (hd.mono_measure hsc)
  rw [hsum, integral_smul_measure, smul_eq_mul] at hi
  have hsplit : (∫ x in K, d x ∂μ) + (∫ x in Kᶜ, d x ∂μ) = ∫ x, d x ∂μ :=
    integral_add_compl hK hd
  have hscaled : q.toReal * (∫ x, d x ∂P) =
      (q * (μ K)⁻¹).toReal * ∫ x in K, d x ∂μ := by
    dsimp only [P]
    rw [compactProbability, integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, mul_assoc]
  have hP : q.toReal ≤ (q * (μ K)⁻¹).toReal := by
    have htop : q * (μ K)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top (measure_ne_top _ _) hq) (ENNReal.inv_ne_top.mpr hmass)
    apply ENNReal.toReal_mono htop
    have hμK : μ K ≤ 1 := prob_le_one
    exact (mul_one q).symm.trans_le (mul_le_mul_right (ENNReal.one_le_inv.mpr hμK) _)
  have hK₀ : 0 ≤ ∫ x in K, d x ∂μ := integral_nonneg fun _ => dist_nonneg
  have hout₀ : 0 ≤ ∫ x in Kᶜ, d x ∂μ := integral_nonneg fun _ => dist_nonneg
  have hqR : q.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (hq.trans (prob_le_one))
  have ha := mul_le_mul_of_nonneg_right hP hK₀
  have hb := mul_le_mul_of_nonneg_left (show (∫ x in K, d x ∂μ) ≤ ∫ x, d x ∂μ by linarith) (sub_nonneg.mpr hqR)
  change (∫ x, d x ∂(μ - q • P)) ≤ _
  change (∫ x, d x ∂μ) = (∫ x, d x ∂(μ - q • P)) + q.toReal * (∫ x, d x ∂P) at hi
  rw [hscaled] at hi
  nlinarith only [hi, hsplit, ha, hb]

variable [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 800000 in
private theorem wasserstein1Transport_le_of_compact_piece {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X)
    (hμ : Integrable (fun x => dist x z) μ) (hν : Integrable (fun x => dist x z) ν)
    {K : Set X} (hK : IsCompact K) {q : ℝ≥0∞} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hqμ : q ≤ μ K) (hqν : q ≤ ν K) :
    wasserstein1Transport μ ν ≤ wasserstein1 μ ν +
      2 * ((∫ x in Kᶜ, dist x z ∂μ) + (∫ x in Kᶜ, dist x z ∂ν) +
        (1 - q.toReal) * ((∫ x, dist x z ∂μ) + ∫ x, dist x z ∂ν)) := by
  let d (x : X) := dist x z
  let P := compactProbability μ K
  let Q := compactProbability ν K
  let U := μ - q • P
  let V := ν - q • Q
  let r := 1 - q
  have hqtop : q ≠ ⊤ := hq₁.ne_top
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq₀.ne' hqtop
  have hr₀ : r ≠ 0 := by
    dsimp [r]
    exact pos_iff_ne_zero.mp (tsub_pos_of_lt hq₁)
  have hrT : r ≠ ⊤ := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) tsub_le_self
  have hP : IsProbabilityMeasure P := compactProbability_probability (hq₀.trans_le hqμ).ne'
  have hQ : IsProbabilityMeasure Q := compactProbability_probability (hq₀.trans_le hqν).ne'
  have hscP : q • P ≤ μ := scaled_compactProbability_le hqμ
  have hscQ : q • Q ≤ ν := scaled_compactProbability_le hqν
  have : IsFiniteMeasure (q • P) := isFiniteMeasure_of_le _ hscP
  have : IsFiniteMeasure (q • Q) := isFiniteMeasure_of_le _ hscQ
  have : IsFiniteMeasure U := isFiniteMeasure_of_le _ (show U ≤ μ from Measure.sub_le)
  have : IsFiniteMeasure V := isFiniteMeasure_of_le _ (show V ≤ ν from Measure.sub_le)
  have hU : U + q • P = μ := Measure.sub_add_cancel_of_le (scaled_compactProbability_le hqμ)
  have hV : V + q • Q = ν := Measure.sub_add_cancel_of_le (scaled_compactProbability_le hqν)
  have hUr : U univ = r := by
    dsimp only [U, r]
    rw [Measure.sub_apply MeasurableSet.univ hscP, smul_apply, smul_eq_mul,
      measure_univ, measure_univ, mul_one]
  have hVr : V univ = r := by
    dsimp only [V, r]
    rw [Measure.sub_apply MeasurableSet.univ hscQ, smul_apply, smul_eq_mul,
      measure_univ, measure_univ, mul_one]
  have hμ0 := hμ.mono_measure (scaled_compactProbability_le hqμ)
  have hν0 := hν.mono_measure (scaled_compactProbability_le hqν)
  have hUi := hμ.mono_measure (show U ≤ μ from Measure.sub_le)
  have hVi := hν.mono_measure (show V ≤ ν from Measure.sub_le)
  have hPi : Integrable d P := (integrable_smul_measure hq₀.ne' hqtop).mp hμ0
  have hQi : Integrable d Q := (integrable_smul_measure hq₀.ne' hqtop).mp hν0
  let T := (∫ x, d x ∂U) + ∫ x, d x ∂V
  have hw : q.toReal * wasserstein1 P Q ≤ wasserstein1 μ ν + T := by
    apply (le_div_iff₀' hqR).1
    apply csSup_le (wasserstein1_set_nonempty P Q)
    rintro _ ⟨f, hf, hfP, hfQ, rfl⟩
    let g (x : X) := f x - f z
    have hg : LipschitzWith 1 g := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
    have hg₀ (x : X) : ‖g x‖ ≤ d x := by
      have h := hg.dist_le_mul x z
      rw [show g z = 0 by simp [g], dist_zero_right, NNReal.coe_one, one_mul] at h
      exact h
    have hi (ρ : Measure X) (hd : Integrable d ρ) : Integrable g ρ :=
      hd.mono' hg.continuous.aestronglyMeasurable (ae_of_all _ hg₀)
    have hb (ρ : Measure X) (hd : Integrable d ρ) :
        |∫ x, g x ∂ρ| ≤ ∫ x, d x ∂ρ :=
      (norm_integral_le_integral_norm _).trans (integral_mono (hi ρ hd).norm hd hg₀)
    have hG := le_wasserstein1 z hμ hν hg (hi μ hμ) (hi ν hν)
    have hGP : (∫ x, g x ∂P) - (∫ x, g x ∂Q) =
        (∫ x, f x ∂P) - (∫ x, f x ∂Q) := by
      simp [g, integral_sub hfP (integrable_const _), integral_sub hfQ (integrable_const _)]
    have hμsplit := integral_add_measure (hi U hUi) (hi (q • P) hμ0)
    have hνsplit := integral_add_measure (hi V hVi) (hi (q • Q) hν0)
    rw [hU, integral_smul_measure, smul_eq_mul] at hμsplit
    rw [hV, integral_smul_measure, smul_eq_mul] at hνsplit
    apply (le_div_iff₀ hqR).2
    dsimp only [T]
    rw [← hGP]
    nlinarith only [hG, hμsplit, hνsplit, (abs_le.mp (hb U hUi)).1, (abs_le.mp (hb V hVi)).2]
  obtain ⟨γ, ⟨hγ₁, hγ₂⟩, hγ⟩ := exists_coupling_cost_eq_wasserstein1_of_compact_support
    (μ := P) (ν := Q) hK (compactProbability_supported μ hK.measurableSet)
      (compactProbability_supported ν hK.measurableSet)
  let Γr := r⁻¹ • U.prod V
  let Γ := q • γ + Γr
  have hΓr₁ : Measure.map Prod.fst Γr = U := by
    dsimp only [Γr]
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hVr, smul_smul,
      ENNReal.inv_mul_cancel hr₀ hrT, one_smul]
  have hΓr₂ : Measure.map Prod.snd Γr = V := by
    dsimp only [Γr]
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, hUr, smul_smul,
      ENNReal.inv_mul_cancel hr₀ hrT, one_smul]
  have hΓ : Γ ∈ transportCouplings μ ν := by
    constructor
    · change Measure.map Prod.fst (q • γ + Γr) = _
      rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, hγ₁, hΓr₁, add_comm, hU]
    · change Measure.map Prod.snd (q • γ + Γr) = _
      rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, hγ₂, hΓr₂, add_comm, hV]
  let cost (p : X × X) := dist p.1 p.2
  have hcost {ζ : Measure (X × X)} {ρ τ : Measure X} (hρ : Measure.map Prod.fst ζ = ρ)
      (hτ : Measure.map Prod.snd ζ = τ) (hρi : Integrable d ρ) (hτi : Integrable d τ) :
      Integrable cost ζ ∧ (∫ p, cost p ∂ζ) ≤ (∫ x, d x ∂ρ) + ∫ x, d x ∂τ := by
    rw [← hρ] at hρi
    rw [← hτ] at hτi
    have hi₁ := hρi.comp_measurable measurable_fst
    have hi₂ := hτi.comp_measurable measurable_snd
    have hbd (p : X × X) : cost p ≤ d p.1 + d p.2 := by
      simpa [cost, d, dist_comm z p.2] using dist_triangle p.1 z p.2
    have hi : Integrable cost ζ := (hi₁.add hi₂).mono'
      (continuous_fst.dist continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by
        change |cost p| ≤ d p.1 + d p.2
        rw [abs_of_nonneg (show 0 ≤ cost p from dist_nonneg)]
        exact hbd p)
    refine ⟨hi, ?_⟩
    rw [← hρ, ← hτ, integral_map measurable_fst.aemeasurable hρi.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hτi.aestronglyMeasurable]
    change (∫ p, cost p ∂ζ) ≤ (∫ p, (d ∘ Prod.fst) p ∂ζ) + ∫ p, (d ∘ Prod.snd) p ∂ζ
    rw [← integral_add' hi₁ hi₂]
    exact integral_mono hi (hi₁.add hi₂) hbd
  have hΓqI : Integrable cost (q • γ) := (hcost hγ₁ hγ₂ hPi hQi).1.smul_measure hqtop
  obtain ⟨hΓrI, hΓrC⟩ := hcost hΓr₁ hΓr₂ hUi hVi
  have hC : (∫ p, cost p ∂Γ) ≤ wasserstein1 μ ν + 2 * T := by
    rw [integral_add_measure hΓqI hΓrI, integral_smul_measure, smul_eq_mul, hγ]
    linarith only [hw, hΓrC]
  have hEμ := residual_firstMoment_le z hμ hK.measurableSet hqμ hq₀.ne'
  have hEν := residual_firstMoment_le z hν hK.measurableSet hqν hq₀.ne'
  have hW : wasserstein1Transport μ ν ≤ ∫ p, cost p ∂Γ :=
    csInf_le ⟨0, fun _ ⟨ρ, _, hρ⟩ => hρ ▸ integral_nonneg fun _ => dist_nonneg⟩ ⟨Γ, hΓ, rfl⟩
  linarith only [hW, hC, hEμ, hEν, show T = (∫ x, d x ∂U) + ∫ x, d x ∂V from rfl]

/-- Kantorovich–Rubinstein duality on a proper metric space for probabilities with finite
first moment. In particular this applies to Euclidean position and phase space. -/
theorem wasserstein1_eq_transport [ProperSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X)
    (hμ : Integrable (fun x => dist x z) μ) (hν : Integrable (fun x => dist x z) ν) :
    wasserstein1 μ ν = wasserstein1Transport μ ν := by
  apply le_antisymm (wasserstein1_le_transport z hμ hν)
  let K (n : ℕ) := Metric.closedBall z n
  let d (x : X) := dist x z
  have hK : Monotone K := fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have hUnion : (⋃ n, K n) = univ := Metric.iUnion_closedBall_nat z
  have hmass (ρ : Measure X) [IsProbabilityMeasure ρ] :
      Tendsto (fun n => ρ (K n)) atTop (𝓝 1) := by
    simpa only [hUnion, measure_univ, Function.comp_def] using (tendsto_measure_iUnion_atTop (μ := ρ) hK)
  have hmoment (ρ : Measure X) (hρ : Integrable d ρ) :
      Tendsto (fun n => ∫ x in (K n)ᶜ, d x ∂ρ) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (s := fun n => (K n)ᶜ)
      (fun _ => Metric.isClosed_closedBall.measurableSet.compl)
      (fun _ _ h => compl_subset_compl.mpr (hK h))
      ⟨0, hρ.integrableOn⟩
    have hEmpty : (⋂ n, (K n)ᶜ) = (∅ : Set X) := by rw [← compl_iUnion, hUnion, compl_univ]
    simpa only [hEmpty, setIntegral_empty] using h
  let δ (n : ℕ) := ((n : ℝ) + 2)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (eventually_ge_atTop n).mono fun m hm => by
      have := (Nat.cast_le.mpr hm : (n : ℝ) ≤ (m : ℝ))
      linarith
  let q (n : ℕ) := min (μ (K n)) (min (ν (K n)) (ENNReal.ofReal (1 - δ n)))
  have hq : Tendsto q atTop (𝓝 1) := by
    have hd : Tendsto (fun n => ENNReal.ofReal (1 - δ n)) atTop (𝓝 1) := by
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hReal : Tendsto (fun n => 1 - δ n) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using hOne.sub hδ
      have hOfReal : Tendsto ENNReal.ofReal (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.continuous_ofReal.tendsto _
      exact hOfReal.comp hReal
    simpa only [min_self] using (hmass μ).min ((hmass ν).min hd)
  have hqR : Tendsto (fun n => q n |>.toReal) atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hq
  have hR := (hmoment μ hμ).add (hmoment ν hν)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hR' := (hOne.sub hqR).mul_const ((∫ x, d x ∂μ) + ∫ x, d x ∂ν)
  have hboundlim : Tendsto (fun n => wasserstein1 μ ν + 2 *
      ((∫ x in (K n)ᶜ, d x ∂μ) + (∫ x in (K n)ᶜ, d x ∂ν) +
        (1 - (q n).toReal) * ((∫ x, d x ∂μ) + ∫ x, d x ∂ν))) atTop (𝓝 (wasserstein1 μ ν)) := by
    simpa only [sub_self, zero_mul, mul_zero, zero_add, add_zero] using
      ((hR.add hR').const_mul 2).const_add (wasserstein1 μ ν)
  apply ge_of_tendsto hboundlim
  filter_upwards [hq.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
  have hδ₀ : 0 < δ n := by dsimp [δ]; positivity
  have hq₁ : q n < 1 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (sub_lt_self _ hδ₀)))
  exact wasserstein1Transport_le_of_compact_piece z hμ hν (isCompact_closedBall z n)
    hn hq₁ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

/-- The coupling cost is the supremum of absolute pairings with (1)-Lipschitz tests. -/
theorem wasserstein1Transport_eq_sup_abs [ProperSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (z : X)
    (hμ : Integrable (fun x => dist x z) μ) (hν : Integrable (fun x => dist x z) ν) :
    wasserstein1Transport μ ν =
      sSup {t : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        t = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
  rw [← wasserstein1_eq_transport z hμ hν]
  have hupper (f : X → ℝ) (hf : LipschitzWith 1 f) :
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wasserstein1 μ ν := by
    have h₁ := integrable_of_lipschitzWith_one hμ hf
    have h₂ := integrable_of_lipschitzWith_one hν hf
    apply abs_le.mpr
    refine ⟨?_, le_wasserstein1 z hμ hν hf h₁ h₂⟩
    have h := le_wasserstein1 z hν hμ hf h₂ h₁
    rw [wasserstein1_comm ν μ] at h
    linarith
  have hB : BddAbove {t : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      t = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
    exact ⟨wasserstein1 μ ν, fun t ⟨f, hf, ht⟩ => ht.symm ▸ hupper f hf⟩
  apply le_antisymm
  · apply csSup_le (wasserstein1_set_nonempty μ ν)
    rintro t ⟨f, hf, _, _, rfl⟩
    exact (le_abs_self _).trans (le_csSup hB ⟨f, hf, rfl⟩)
  · refine csSup_le ⟨0, ?_⟩ ?_
    · exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
    · rintro t ⟨f, hf, rfl⟩
      exact hupper f hf

end

end ColdMeanField

import ColdMeanField.Section2.MinimizerGeometry
import ColdMeanField.Section2.NewtonShell

/-!
# Section 2: Lemma 2.1 Eq. (2.3) (Support and Energy Bounds) and Virial Identity

Completes Lemma 2.1 by proving:
- Eq. (2.3a): Support bound `max_i |y_i| ≤ R √(3 - 2/N)` via shell averaging of `m_i`.
- Eq. (2.3b): Energy upper bound `E_N(y) ≤ 9/(10R) - 3/(5NR)` via i.i.d. uniform-ball trial
  variables `Z_1, ..., Z_N ~ φ_R`.
- Virial identity `U_N = R⁻³ M_{2,N}` and mean one-label energy `μ̄ = (5/3) E_N(y)` (used in
  Lemma 2.3).
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory

namespace ColdMeanField

/-! ### Part 1: Shell measure auxiliary lemmas & Eq. (2.3a) Support Bound -/

lemma shellMeasure_singleton_zero {a : ℝ} (ha : 0 < a) (z : R3) :
    shellMeasure a {z} = 0 := by
  unfold shellMeasure
  rw [Measure.map_apply (measurable_smul_sphere a) (measurableSet_singleton z),
    smul_apply, smul_eq_mul]
  by_cases hz : ‖z‖ = a
  · let u : Metric.sphere (0 : R3) 1 :=
      ⟨a⁻¹ • z, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos ha, hz, inv_mul_cancel₀ ha.ne']⟩
    have hpre : (fun v : Metric.sphere (0 : R3) 1 => a • v.val) ⁻¹' {z} = {u} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, u]
      constructor
      · intro h
        calc v.val = a⁻¹ • (a • v.val) := (inv_smul_smul₀ ha.ne' _).symm
          _ = a⁻¹ • z := by rw [h]
      · intro h
        rw [h, smul_inv_smul₀ ha.ne']
    rw [hpre, toSphere_singleton_zero, mul_zero]
  · have hpre : (fun v : Metric.sphere (0 : R3) 1 => a • v.val) ⁻¹' {z} = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hz
      rw [← h, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp v.2, mul_one]
    rw [hpre, measure_empty, mul_zero]

lemma integral_shellMeasure_norm_sq {a : ℝ} (ha : 0 < a) :
    ∫ x, ‖x‖ ^ 2 ∂shellMeasure a = a ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x : R3 => ‖x‖ ^ 2) (shellMeasure a) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [integral_shellMeasure a hmeas]
  have hconst : ∀ u : Metric.sphere (0 : R3) 1, ‖a • u.val‖ ^ 2 = a ^ 2 := fun u => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  simp_rw [hconst, integral_const, volume_toSphere_real_R3_univ, smul_eq_mul]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

lemma integrable_shellMeasure_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : R3 => ‖x‖ ^ 2) (shellMeasure a) := by
  have : IsProbabilityMeasure (shellMeasure a) := shellMeasure_isProbabilityMeasure a
  refine Integrable.mono' (integrable_const (a ^ 2)) (continuous_norm.pow 2).aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂shellMeasure a, ‖x‖ = a := by
    unfold shellMeasure
    rw [ae_map_iff (measurable_smul_sphere a).aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet]
    refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]

/-- **Lemma 2.1, Eq. (2.3a)**: Support bound for every global minimizer:
`‖y_i‖ ≤ R √(3 - 2/N)` for every `i : Fin N`. -/
theorem IsGlobalMinimizer.norm_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) (i : Fin N) :
    ‖y i‖ ≤ R * Real.sqrt (3 - 2 / (N : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have : IsProbabilityMeasure (shellMeasure R) := shellMeasure_isProbabilityMeasure R
  -- Almost every x under σ_R avoids all labels y_j (j ≠ i)
  have hae_le : ∀ᵐ x ∂shellMeasure R, oneLabelEnergy R y i (y i) ≤ oneLabelEnergy R y i x := by
    have havoid : ∀ j ∈ Finset.univ.erase i, ∀ᵐ x ∂shellMeasure R, x ≠ y j := by
      intro j _
      rw [ae_iff]
      have : {x : R3 | ¬ x ≠ y j} = {y j} := by ext x; simp
      rw [this]
      exact shellMeasure_singleton_zero hR (y j)
    have hall : ∀ᵐ x ∂shellMeasure R, ∀ j ∈ Finset.univ.erase i, x ≠ y j :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr havoid
    filter_upwards [hall] with x hx
    exact hy.oneLabel_le hNpos i fun j hji => hx j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  -- Integrability of oneLabelEnergy R y i against shellMeasure R
  have hint_term : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun x : R3 => coulombG (x - y j)) (shellMeasure R) := fun j _ => by
    have hcomm : (fun x : R3 => coulombG (x - y j)) = fun x => coulombG (y j - x) := by
      ext x; exact coulombG_sub_comm x (y j)
    rw [hcomm]
    exact integrable_shellMeasure_coulombG hR (y j)
  have hint_m : Integrable (oneLabelEnergy R y i) (shellMeasure R) := by
    unfold oneLabelEnergy
    exact ((integrable_finsetSum _ hint_term).const_mul _).add
      ((integrable_shellMeasure_norm_sq hR).const_mul _)
  have hint_le : oneLabelEnergy R y i (y i) ≤ ∫ x, oneLabelEnergy R y i x ∂shellMeasure R := by
    have h1 := integral_mono_ae (integrable_const _) hint_m hae_le
    simpa [integral_const] using h1
  -- Evaluate the integral of oneLabelEnergy on ∂B_R
  have hint_eval : ∫ x, oneLabelEnergy R y i x ∂shellMeasure R =
      (N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, (max ‖y j‖ R)⁻¹) + (2 * R)⁻¹ := by
    unfold oneLabelEnergy
    have hpair_int : Integrable (fun x : R3 => (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, coulombG (x - y j))
        (shellMeasure R) :=
      (integrable_finsetSum _ hint_term).const_mul _
    rw [integral_add hpair_int ((integrable_shellMeasure_norm_sq hR).const_mul _),
      integral_const_mul, integral_const_mul, integral_shellMeasure_norm_sq hR,
      integral_finsetSum _ hint_term]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm : (fun x : R3 => coulombG (x - y j)) = fun x => coulombG (y j - x) := by
        ext x; exact coulombG_sub_comm x (y j)
      rw [hcomm, integral_shellMeasure_coulombG hR (y j)]
    · field_simp [hR.ne']
  -- Bound each (max ‖y j‖ R)⁻¹ ≤ R⁻¹
  have hsum_le : ∑ j ∈ Finset.univ.erase i, (max ‖y j‖ R)⁻¹ ≤ ((N - 1 : ℕ) : ℝ) * R⁻¹ := by
    calc ∑ j ∈ Finset.univ.erase i, (max ‖y j‖ R)⁻¹
        ≤ ∑ _ ∈ Finset.univ.erase i, R⁻¹ :=
          Finset.sum_le_sum fun j _ => inv_anti₀ hR (le_max_right _ _)
      _ = ((Finset.univ.erase i).card : ℝ) * R⁻¹ := by simp
      _ = ((N - 1 : ℕ) : ℝ) * R⁻¹ := by simp
  -- Discard nonnegative interaction term in oneLabelEnergy R y i (y i)
  have hquad_le : (2 * R ^ 3)⁻¹ * ‖y i‖ ^ 2 ≤ oneLabelEnergy R y i (y i) := by
    unfold oneLabelEnergy
    have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => coulombG_nonneg _)
    linarith
  have hbound_sq : ‖y i‖ ^ 2 ≤ R ^ 2 * (3 - 2 / (N : ℝ)) := by
    have h1 : (2 * R ^ 3)⁻¹ * ‖y i‖ ^ 2 ≤ (N : ℝ)⁻¹ * (((N - 1 : ℕ) : ℝ) * R⁻¹) + (2 * R)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNr.le)
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R ^ 3)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast] at hmul
    have hlhs : 2 * R ^ 3 * ((2 * R ^ 3)⁻¹ * ‖y i‖ ^ 2) = ‖y i‖ ^ 2 := by
      field_simp [hR.ne']
    have hrhs : 2 * R ^ 3 * ((N : ℝ)⁻¹ * (((N : ℝ) - 1) * R⁻¹) + (2 * R)⁻¹) =
        R ^ 2 * (3 - 2 / (N : ℝ)) := by
      field_simp [hR.ne', hNr.ne']
      ring
    linarith
  have h3_nn : 0 ≤ 3 - 2 / (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 2 / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hN2
    linarith
  have hsq_eq : (R * Real.sqrt (3 - 2 / (N : ℝ))) ^ 2 = R ^ 2 * (3 - 2 / (N : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt h3_nn]
  have hrhs_nn : 0 ≤ R * Real.sqrt (3 - 2 / (N : ℝ)) := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp (hsq_eq ▸ hbound_sq)

/-! ### Part 2: I.i.d. Uniform-Ball Trial & Eq. (2.3b) Energy Upper Bound -/

lemma ballMeasure_singleton_zero {a : ℝ} (_ha : 0 < a) (z : R3) :
    ballMeasure a {z} = 0 := by
  unfold ballMeasure
  rw [withDensity_apply _ (measurableSet_singleton z), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

lemma measurePreserving_pi_eval_pair {N : ℕ} {μ : Measure R3} [IsProbabilityMeasure μ]
    {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun Z : Fin N → R3 => (Z i, Z j))
      (Measure.pi fun _ : Fin N => μ) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  have hpre : (fun Z : Fin N → R3 => (Z i, Z j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k : Fin N => if k = i then s else if k = j then t else Set.univ) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨hsi, htj⟩ k
      by_cases hki : k = i
      · subst hki; simpa using hsi
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using htj
        · simp [hki, hkj]
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      μ (if k = i then s else if k = j then t else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  simp [hij.symm, hrest]

lemma orderedPairs_card (N : ℕ) : (orderedPairs N).card = N * (N - 1) / 2 := by
  have h2 : 2 * (orderedPairs N).card = N * (N - 1) := by
    have hne : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card = N * (N - 1) := by
      have hpart : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card +
          (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N * N := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N × Fin N)))
          (p := fun p : Fin N × Fin N => p.1 ≠ p.2)
        simpa [Fintype.card_prod] using hsum
      have hdiag : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
        have : Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2) =
            Finset.univ.image (fun i : Fin N => (i, i)) := by
          ext ⟨a, b⟩
          simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
        simp
      rw [hdiag] at hpart
      rcases N with _ | m
      · simp at hpart ⊢
      · simp only [Nat.add_sub_cancel]
        nlinarith
    have hunion : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
        orderedPairs N ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
      ext ⟨i, j⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (orderedPairs N)
        (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (mem_orderedPairs.mp hp1) (Finset.mem_filter.mp hp2).2
    have hcard_eq : (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)).card =
        (orderedPairs N).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; exact mem_orderedPairs.mpr (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orderedPairs.mp hp⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq] at hne
    omega
  omega

lemma integrable_ballMeasure_prod_coulombG {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : R3 × R3 => coulombG (p.1 - p.2)) ((ballMeasure R).prod (ballMeasure R)) := by
  have : IsProbabilityMeasure (ballMeasure R) := ballMeasure_isProbabilityMeasure hR
  have hmeas : Measurable (fun p : R3 × R3 => coulombG (p.1 - p.2)) :=
    measurable_coulombG.comp (measurable_fst.sub measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h1 : ∀ p : R3 × R3, ‖coulombG (p.1 - p.2)‖ₑ = ENNReal.ofReal (coulombG (p.1 - p.2)) := fun p =>
    Real.eNorm_eq_ofReal (coulombG_nonneg _)
  simp_rw [h1]
  have hmeas' : AEMeasurable (fun p : R3 × R3 => ENNReal.ofReal (coulombG (p.1 - p.2)))
      ((ballMeasure R).prod (ballMeasure R)) :=
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
  rw [lintegral_prod _ hmeas']
  have hinner : ∀ x : R3, ∫⁻ z, ENNReal.ofReal (coulombG (x - z)) ∂ballMeasure R =
      ENNReal.ofReal (ballPotential R x) := by
    intro x
    have hint_z : Integrable (fun z : R3 => coulombG (x - z)) (ballMeasure R) := by
      unfold ballMeasure ballDensity
      have hd_meas : Measurable (fun z : R3 => ENNReal.ofReal
          (if ‖z‖ < R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0)) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const)
      rw [integrable_withDensity_iff_integrable_smul' hd_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hpt : (fun z : R3 =>
          (ENNReal.ofReal (if ‖z‖ < R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0)).toReal •
            coulombG (x - z)) =
          (Metric.ball (0 : R3) R).indicator (fun z => ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ * coulombG (x - z)) := by
        ext z
        by_cases hz : ‖z‖ < R
        · have hmem : z ∈ Metric.ball (0 : R3) R := by simpa [Metric.mem_ball, dist_zero_right] using hz
          simp only [hz, ↓reduceIte, Set.indicator_of_mem hmem,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹), smul_eq_mul]
        · have hmem : z ∉ Metric.ball (0 : R3) R := by simpa [Metric.mem_ball, dist_zero_right] using hz
          simp only [hz, ↓reduceIte, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero,
            ENNReal.toReal_zero, zero_smul]
      rw [hpt, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      exact (integrableOn_coulombG_ball x hR).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall fun _ => coulombG_nonneg _),
      integral_ballMeasure_coulombG hR x]
  simp_rw [hinner]
  have hle : ∀ x : R3, ballPotential R x ≤ 3 / (2 * R) := fun x => by
    unfold ballPotential
    split_ifs with hx
    · linarith [show 0 ≤ ‖x‖ ^ 2 / (2 * R ^ 3) by positivity]
    · push Not at hx
      have h1 : ‖x‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hx.le
      have h2 : R⁻¹ ≤ 3 / (2 * R) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hR (by positivity)]
        linarith
      linarith
  calc ∫⁻ x, ENNReal.ofReal (ballPotential R x) ∂ballMeasure R
      ≤ ∫⁻ _, ENNReal.ofReal (3 / (2 * R)) ∂ballMeasure R :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
    _ = ENNReal.ofReal (3 / (2 * R)) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Lemma 2.1, Eq. (2.3b)**: Energy upper bound for every global minimizer:
`E_N(y) ≤ 9 / (10 R) - 3 / (5 N R)`. -/
theorem IsGlobalMinimizer.energyN_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) :
    energyN R y ≤ 9 / (10 * R) - 3 / (5 * (N : ℝ) * R) := by
  have : IsProbabilityMeasure (ballMeasure R) := ballMeasure_isProbabilityMeasure hR
  let μ : Measure (Fin N → R3) := Measure.pi fun _ : Fin N => ballMeasure R
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  -- Almost every Z ~ μ has distinct positions (Function.Injective Z)
  have hae_inj : ∀ᵐ Z ∂μ, Function.Injective Z := by
    have hpair_zero : ∀ p ∈ orderedPairs N, μ {Z : Fin N → R3 | Z p.1 = Z p.2} = 0 := by
      intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_orderedPairs.mp hp)
      have hmp := measurePreserving_pi_eval_pair (μ := ballMeasure R) hne
      have hdiag_meas : MeasurableSet {q : R3 × R3 | q.1 = q.2} :=
        isClosed_eq continuous_fst continuous_snd |>.measurableSet
      have hpre : (fun Z : Fin N → R3 => (Z p.1, Z p.2)) ⁻¹' {q : R3 × R3 | q.1 = q.2} =
          {Z : Fin N → R3 | Z p.1 = Z p.2} := rfl
      rw [← hpre, hmp.measure_preimage hdiag_meas.nullMeasurableSet, Measure.prod_apply hdiag_meas]
      have hsec : ∀ x : R3, ballMeasure R (Prod.mk x ⁻¹' {q : R3 × R3 | q.1 = q.2}) = 0 := fun x => by
        have : Prod.mk x ⁻¹' {q : R3 × R3 | q.1 = q.2} = {x} := by ext z; simp [eq_comm]
        rw [this]
        exact ballMeasure_singleton_zero hR x
      simp_rw [hsec]
      simp
    have hpair_ae : ∀ p ∈ orderedPairs N, ∀ᵐ Z ∂μ, Z p.1 ≠ Z p.2 := by
      intro p hp
      rw [ae_iff]
      have : {Z : Fin N → R3 | ¬ Z p.1 ≠ Z p.2} = {Z : Fin N → R3 | Z p.1 = Z p.2} := by
        ext Z; simp
      rw [this]
      exact hpair_zero p hp
    have hall : ∀ᵐ Z ∂μ, ∀ p ∈ orderedPairs N, Z p.1 ≠ Z p.2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hpair_ae
    filter_upwards [hall] with Z hZ a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hZ (a, b) (mem_orderedPairs.mpr hlt) hab
    · exact hZ (b, a) (mem_orderedPairs.mpr hgt) hab.symm
  have hae_le : ∀ᵐ Z ∂μ, energyN R y ≤ energyN R Z := by
    filter_upwards [hae_inj] with Z hZ
    exact hy.le_energyN hZ
  -- Integrability and exact expectation of each pair term
  have hpair_int : ∀ p ∈ orderedPairs N, Integrable (fun Z : Fin N → R3 => coulombG (Z p.1 - Z p.2)) μ := by
    intro p hp
    have hmp := measurePreserving_pi_eval_pair (μ := ballMeasure R) (ne_of_lt (mem_orderedPairs.mp hp))
    exact hmp.integrable_comp_of_integrable (integrable_ballMeasure_prod_coulombG hR)
  have hpair_exp : ∀ p ∈ orderedPairs N,
      ∫ Z, coulombG (Z p.1 - Z p.2) ∂μ = 6 / (5 * R) := by
    intro p hp
    have hmp := measurePreserving_pi_eval_pair (μ := ballMeasure R) (ne_of_lt (mem_orderedPairs.mp hp))
    have hmeas_g : AEStronglyMeasurable (fun q : R3 × R3 => coulombG (q.1 - q.2))
        ((ballMeasure R).prod (ballMeasure R)) :=
      (measurable_coulombG.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h1 : ∫ Z, coulombG (Z p.1 - Z p.2) ∂μ =
        ∫ q, coulombG (q.1 - q.2) ∂((ballMeasure R).prod (ballMeasure R)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas_g)]
    rw [h1, integral_prod _ (integrable_ballMeasure_prod_coulombG hR), ballMeasure_double_coulombG hR]
  -- Integrability and exact expectation of each quadratic term
  have hquad_ball_int : Integrable (fun x : R3 => ‖x‖ ^ 2) (ballMeasure R) := by
    refine Integrable.mono' (integrable_const (R ^ 2)) (continuous_norm.pow 2).aestronglyMeasurable ?_
    have hae_ball : ∀ᵐ x ∂ballMeasure R, ‖x‖ < R := by
      unfold ballMeasure ballDensity
      have hd_meas : Measurable (fun x : R3 => ENNReal.ofReal
          (if ‖x‖ < R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0)) :=
        ENNReal.measurable_ofReal.comp
          (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
            measurable_const measurable_const)
      rw [ae_withDensity_iff hd_meas]
      refine Filter.Eventually.of_forall fun x hx => ?_
      by_contra hnot
      simp [hnot] at hx
    filter_upwards [hae_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hx.le
  have hquad_int : ∀ i : Fin N, Integrable (fun Z : Fin N → R3 => ‖Z i‖ ^ 2) μ := fun i =>
    (measurePreserving_eval (fun _ : Fin N => ballMeasure R) i).integrable_comp_of_integrable hquad_ball_int
  have hquad_exp : ∀ i : Fin N, ∫ Z, ‖Z i‖ ^ 2 ∂μ = 3 * R ^ 2 / 5 := fun i => by
    have hmp := measurePreserving_eval (fun _ : Fin N => ballMeasure R) i
    have h1 : ∫ Z, ‖Z i‖ ^ 2 ∂μ = ∫ x, ‖x‖ ^ 2 ∂ballMeasure R := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (continuous_norm.pow 2).aestronglyMeasurable)]
    rw [h1, ballMeasure_second_moment hR]
  have hint_E : Integrable (energyN R) μ := by
    unfold energyN
    exact ((integrable_finsetSum _ hpair_int).const_mul _).add
      ((integrable_finsetSum _ fun i _ => hquad_int i).const_mul _)
  have hle_exp : energyN R y ≤ ∫ Z, energyN R Z ∂μ := by
    have h1 := integral_mono_ae (integrable_const _) hint_E hae_le
    simpa [integral_const] using h1
  -- Evaluate ∫ energyN R Z ∂μ
  have hexp_val : ∫ Z, energyN R Z ∂μ = 9 / (10 * R) - 3 / (5 * (N : ℝ) * R) := by
    unfold energyN
    rw [integral_add ((integrable_finsetSum _ hpair_int).const_mul _)
        ((integrable_finsetSum _ fun i _ => hquad_int i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ hpair_int, integral_finsetSum _ fun i _ => hquad_int i]
    rw [Finset.sum_congr rfl hpair_exp, Finset.sum_congr rfl fun i _ => hquad_exp i]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, orderedPairs_card]
    have hdiv2 : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have heven : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
      have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel heven
      have hsub : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      linarith
    rw [hdiv2]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hR.ne', hNr]
    ring
  linarith

/-! ### Part 3: Virial Identity and Mean One-Label Energy (for Lemma 2.3) -/

/-- Virial identity for any global minimizer `y`:
`U_N = R⁻³ M_{2,N}`, where `U_N = (1/N²) ∑_{i<j} g(y_i - y_j)` and `M_{2,N} = (1/N) ∑_i |y_i|²`. -/
theorem IsGlobalMinimizer.virial_identity {R : ℝ} (_hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) :
    ((N : ℝ) ^ 2)⁻¹ * (∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2)) =
      (R ^ 3)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ 2) := by
  have hinj := hy.injective
  have h1 : ∑ i : Fin N, ⟪discreteForce y i, y i⟫ = -(R ^ 3)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ 2 := by
    have hpt : ∀ i : Fin N, ⟪discreteForce y i, y i⟫ = -(R ^ 3)⁻¹ * ‖y i‖ ^ 2 := fun i => by
      rw [hy.force_eq hN i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    simp_rw [hpt, ← Finset.mul_sum]
  have h2 : ∑ i : Fin N, ⟪discreteForce y i, y i⟫ =
      -(N : ℝ)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2) := by
    have hpt : ∀ i : Fin N, ⟪discreteForce y i, y i⟫ =
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ⟪forceK (y i - y j), y i⟫ := fun i => by
      simp only [discreteForce, inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp_rw [hpt, ← Finset.mul_sum]
    have hpair : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ⟪forceK (y i - y j), y i⟫ =
        -∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2) := by
      have hfilt : ∀ f : Fin N → Fin N → ℝ,
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), f p.1 p.2 := by
        intro f
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [eq_comm]
      have hunion : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2) =
          orderedPairs N ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1) := by
        ext ⟨i, j⟩
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (orderedPairs N)
          (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (mem_orderedPairs.mp hp1) (Finset.mem_filter.mp hp2).2
      rw [hfilt, hunion, Finset.sum_union hdisj]
      have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1),
            ⟪forceK (y p.1 - y p.2), y p.1⟫ =
          ∑ p ∈ orderedPairs N, ⟪forceK (y p.2 - y p.1), y p.2⟫ := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; exact mem_orderedPairs.mpr (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orderedPairs.mp hp⟩, rfl⟩
        · intro _ _; rfl
      rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : y p.1 - y p.2 ≠ 0 := sub_ne_zero.mpr fun h => ne_of_lt (mem_orderedPairs.mp hp) (hinj h)
      have hnorm_ne : ‖y p.1 - y p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hodd : forceK (y p.2 - y p.1) = -forceK (y p.1 - y p.2) := by
        rw [← neg_sub (y p.1) (y p.2), forceK_neg]
      rw [hodd, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
      unfold forceK coulombG
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hnorm_ne]
    rw [hpair]
    ring
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h3 := h1.symm.trans h2
  have h4 := congrArg (fun t => -(N : ℝ)⁻¹ * t) h3
  have hlhs : -(N : ℝ)⁻¹ * (-(R ^ 3)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ 2) =
      (R ^ 3)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ 2) := by ring
  have hrhs : -(N : ℝ)⁻¹ * (-(N : ℝ)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2)) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2) := by
    field_simp [hN_ne]
  rw [hlhs, hrhs] at h4
  exact h4.symm

/-- Mean of the optimal one-label energies equals `(5/3) E_N(y)` (Section 2, p. 6):
`(1/N) ∑_i m_i(y_i) = (5/3) E_N(y)`. -/
theorem IsGlobalMinimizer.mean_oneLabelEnergy {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : IsGlobalMinimizer R y) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, oneLabelEnergy R y i (y i) = (5 / 3 : ℝ) * energyN R y := by
  let U : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2)
  let M2 : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ ^ 2
  have hvir : U = (R ^ 3)⁻¹ * M2 := hy.virial_identity hR hN
  have hE : energyN R y = U + (2 * R ^ 3)⁻¹ * M2 := by
    unfold energyN
    dsimp only [U, M2]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    field_simp [hN_ne, hR_ne]
  have hmean : (N : ℝ)⁻¹ * ∑ i : Fin N, oneLabelEnergy R y i (y i) =
      2 * U + (2 * R ^ 3)⁻¹ * M2 := by
    unfold oneLabelEnergy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    have hpair : ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2) =
        (2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j) :=
      sum_orderedPairs_eq_half _ fun a b => coulombG_sub_comm (y a) (y b)
    dsimp only [U, M2]
    rw [hpair]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hR_ne : R ≠ 0 := hR.ne'
    field_simp [hN_ne, hR_ne]
  rw [hmean, hE, hvir]
  have hR_ne : R ≠ 0 := hR.ne'
  field_simp [hR_ne]
  ring

end ColdMeanField

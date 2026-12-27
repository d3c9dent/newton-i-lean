import Mathlib
import ColdMeanField.Section2.MinimizerBounds
import ColdMeanField.Section2.HeatKernel
import ColdMeanField.Section2.CoulombDuality

/-!
# Section 2: Equilibrium Splitting (Eq. 2.6), Wasserstein-1 Distance, and Static Transport (Lemma 2.2)

This module proves:
1. Continuous confined Coulomb energy `contEnergy R μ`, exact evaluation
   `contEnergy R (ballMeasure R) = 9 / (10 * R)`, and **Eq. (2.6) equilibrium splitting**:
   `contEnergy R μ - 9 / (10 * R) = (1/2) D(μ - φ_R) + ∫ ζ_R dμ ≥ 0`.
2. Kantorovich-Rubinstein Wasserstein-1 distance `wasserstein1` on any pseudo-metric space,
   together with its fundamental properties (lower bound by any 1-Lipschitz test, upper bound
   by centered 1-Lipschitz tests, triangle inequality, and Lipschitz pushforward bound).
3. Shell-smeared empirical measure `shellSmeared y a = ν_N * σ_a`, its exact finite Coulomb
   energy and upper bound `E(ν_N * σ_a) ≤ E_N(y) + 1/(2 N a) + a²/(2 R³)`, and the
   **lower bound of Lemma 2.2**: `(3/4) R h ≤ W_1(ν_N, φ_R)`.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory

namespace ColdMeanField

/-! ### Part 1: Continuous Confined Coulomb Energy and Eq. (2.6) Equilibrium Splitting -/

/-- Continuous confined Coulomb energy (Section 2, p. 5):
`E(μ) = (1/2) ∬ g(x - z) dμ(x) dμ(z) + (1/(2 R³)) ∫ |x|² dμ(x)`. -/
noncomputable def contEnergy (R : ℝ) (μ : Measure R3) : ℝ :=
  (1 / 2 : ℝ) * coulombPair μ μ + (2 * R ^ 3)⁻¹ * ∫ x : R3, ‖x‖ ^ 2 ∂μ

lemma ballMeasure_hasFiniteCoulombEnergy {R : ℝ} (hR : 0 < R) :
    HasFiniteCoulombEnergy (ballMeasure R) where
  isFinite := by
    have := ballMeasure_isProbabilityMeasure hR
    infer_instance
  singleton_zero := ballMeasure_singleton_zero hR
  integrable_self := integrable_ballMeasure_prod_coulombG hR

lemma coulombPair_ballMeasure_self {R : ℝ} (hR : 0 < R) :
    coulombPair (ballMeasure R) (ballMeasure R) = 6 / (5 * R) := by
  unfold coulombPair
  have := ballMeasure_isProbabilityMeasure hR
  rw [integral_prod _ (integrable_ballMeasure_prod_coulombG hR), ballMeasure_double_coulombG hR]

/-- Exact energy of the equilibrium uniform ball: `E(φ_R) = 9 / (10 R)`. -/
theorem contEnergy_ballMeasure {R : ℝ} (hR : 0 < R) :
    contEnergy R (ballMeasure R) = 9 / (10 * R) := by
  unfold contEnergy
  rw [coulombPair_ballMeasure_self hR, ballMeasure_second_moment hR]
  field_simp [hR.ne']
  ring

/-- `coulombPair μ (ballMeasure R) = ∫ ballPotential R x ∂μ`. -/
lemma coulombPair_ballMeasure_right {R : ℝ} (hR : 0 < R) {μ : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) :
    coulombPair μ (ballMeasure R) = ∫ x : R3, ballPotential R x ∂μ := by
  have := hμ.isFinite
  have := ballMeasure_isProbabilityMeasure hR
  unfold coulombPair
  rw [integral_prod _ (integrable_coulombG_prod hμ (ballMeasure_hasFiniteCoulombEnergy hR))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_ballMeasure_coulombG hR x

lemma integrable_ballPotential {R : ℝ} (hR : 0 < R) (μ : Measure R3) [IsFiniteMeasure μ] :
    Integrable (ballPotential R) μ := by
  have hmeas : Measurable (ballPotential R) := by
    unfold ballPotential
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (measurable_const.sub ((measurable_norm.pow_const 2).div_const _))
      measurable_norm.inv
  refine Integrable.mono' (integrable_const (3 / (2 * R))) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · unfold ballPotential
    split_ifs with hx
    · linarith [show 0 ≤ ‖x‖ ^ 2 / (2 * R ^ 3) by positivity]
    · push Not at hx
      have h1 : ‖x‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hx.le
      have h2 : R⁻¹ ≤ 3 / (2 * R) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hR (by positivity)]; linarith
      linarith
  · unfold ballPotential
    split_ifs with hx
    · have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hx
      have hle : ‖x‖ ^ 2 / (2 * R ^ 3) ≤ 1 / (2 * R) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hR]
      have h3 : 1 / (2 * R) ≤ 3 / (2 * R) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    · positivity

lemma integrable_zetaR {R : ℝ} (hR : 0 < R) {μ : Measure R3} [IsFiniteMeasure μ]
    (hM2 : Integrable (fun x : R3 => ‖x‖ ^ 2) μ) :
    Integrable (zetaR R) μ := by
  unfold zetaR
  have h1 : Integrable (fun x : R3 => ballPotential R x + ‖x‖ ^ 2 / (2 * R ^ 3)) μ :=
    (integrable_ballPotential hR μ).add (hM2.div_const _)
  exact h1.sub (integrable_const _)

/-- **Eq. (2.6) Equilibrium Splitting** (Section 2, p. 5):
For every probability measure `μ` with finite Coulomb energy and finite second moment,
`E(μ) - 9/(10 R) = (1/2) D(μ - φ_R) + ∫ ζ_R dμ`. -/
theorem equilibrium_splitting {R : ℝ} (hR : 0 < R) {μ : Measure R3}
    [IsProbabilityMeasure μ] (hμ : HasFiniteCoulombEnergy μ)
    (hM2 : Integrable (fun x : R3 => ‖x‖ ^ 2) μ) :
    contEnergy R μ - 9 / (10 * R) =
      (1 / 2 : ℝ) * coulombDiscrepancy μ (ballMeasure R) + ∫ x : R3, zetaR R x ∂μ := by
  have hV : Integrable (ballPotential R) μ := integrable_ballPotential hR μ
  have hq : Integrable (fun x : R3 => ‖x‖ ^ 2 / (2 * R ^ 3)) μ := hM2.div_const _
  have hVq : Integrable (fun x : R3 => ballPotential R x + ‖x‖ ^ 2 / (2 * R ^ 3)) μ := hV.add hq
  have hzeta_int : ∫ x : R3, zetaR R x ∂μ =
      (∫ x : R3, ballPotential R x ∂μ) + (2 * R ^ 3)⁻¹ * (∫ x : R3, ‖x‖ ^ 2 ∂μ) - 3 / (2 * R) := by
    unfold zetaR
    rw [integral_sub hVq (integrable_const _), integral_add hV hq, integral_const]
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hdiv : ∫ x : R3, ‖x‖ ^ 2 / (2 * R ^ 3) ∂μ = (2 * R ^ 3)⁻¹ * ∫ x : R3, ‖x‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [hdiv]
  rw [hzeta_int, ← coulombPair_ballMeasure_right hR hμ]
  unfold contEnergy coulombDiscrepancy
  rw [coulombPair_ballMeasure_self hR]
  field_simp [hR.ne']
  ring

/-- Nonnegativity corollary of Eq. (2.6): `E(μ) ≥ 9 / (10 R)`. -/
theorem contEnergy_ge_equilibrium {R : ℝ} (hR : 0 < R) {μ : Measure R3}
    [IsProbabilityMeasure μ] (hμ : HasFiniteCoulombEnergy μ)
    (hM2 : Integrable (fun x : R3 => ‖x‖ ^ 2) μ) :
    9 / (10 * R) ≤ contEnergy R μ := by
  have hsplit := equilibrium_splitting hR hμ hM2
  have hD : 0 ≤ coulombDiscrepancy μ (ballMeasure R) :=
    coulombDiscrepancy_nonneg hμ (ballMeasure_hasFiniteCoulombEnergy hR)
  have hZ : 0 ≤ ∫ x : R3, zetaR R x ∂μ := integral_nonneg fun x => zetaR_nonneg hR x
  linarith

/-! ### Part 2: Kantorovich-Rubinstein Wasserstein-1 Distance `W_1` -/

/-- Kantorovich-Rubinstein Wasserstein-1 distance on a pseudo-metric space `X`:
`W_1(μ, ν) = sup { ∫ φ dμ - ∫ φ dν | φ is 1-Lipschitz and integrable against μ, ν }`. -/
noncomputable def wasserstein1 {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sSup {t : ℝ | ∃ φ : X → ℝ, LipschitzWith 1 φ ∧
    Integrable φ μ ∧ Integrable φ ν ∧ t = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν}

lemma wasserstein1_set_nonempty {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    ({t : ℝ | ∃ φ : X → ℝ, LipschitzWith 1 φ ∧
      Integrable φ μ ∧ Integrable φ ν ∧ t = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν}).Nonempty :=
  ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one,
    integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩

lemma wasserstein1_set_bddAbove {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : X) (hμ : Integrable (fun x => dist x x₀) μ) (hν : Integrable (fun x => dist x x₀) ν) :
    BddAbove {t : ℝ | ∃ φ : X → ℝ, LipschitzWith 1 φ ∧
      Integrable φ μ ∧ Integrable φ ν ∧ t = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν} := by
  refine ⟨(∫ x, dist x x₀ ∂μ) + (∫ x, dist x x₀ ∂ν), ?_⟩
  rintro t ⟨φ, hlip, hφμ, hφν, rfl⟩
  have hdiff : ∫ x, φ x ∂μ - ∫ x, φ x ∂ν =
      (∫ x, (φ x - φ x₀) ∂μ) - (∫ x, (φ x - φ x₀) ∂ν) := by
    rw [integral_sub hφμ (integrable_const _), integral_sub hφν (integrable_const _),
      integral_const, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [hdiff]
  have hbd : ∀ x : X, ‖φ x - φ x₀‖ ≤ dist x x₀ := fun x => by
    have := hlip.dist_le_mul x x₀
    simpa [Real.dist_eq] using this
  have h1 : ∫ x, (φ x - φ x₀) ∂μ ≤ ∫ x, dist x x₀ ∂μ :=
    le_trans (le_abs_self _) (le_trans (norm_integral_le_integral_norm _)
      (integral_mono (hφμ.sub (integrable_const _)).norm hμ hbd))
  have h2 : -(∫ x, (φ x - φ x₀) ∂ν) ≤ ∫ x, dist x x₀ ∂ν :=
    le_trans (neg_le_abs _) (le_trans (norm_integral_le_integral_norm _)
      (integral_mono (hφν.sub (integrable_const _)).norm hν hbd))
  linarith

lemma wasserstein1_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : X) (hμ : Integrable (fun x => dist x x₀) μ) (hν : Integrable (fun x => dist x x₀) ν) :
    0 ≤ wasserstein1 μ ν :=
  le_csSup (wasserstein1_set_bddAbove x₀ hμ hν)
    ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one,
      integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩

lemma le_wasserstein1 {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : X) (hμ : Integrable (fun x => dist x x₀) μ) (hν : Integrable (fun x => dist x x₀) ν)
    {φ : X → ℝ} (hlip : LipschitzWith 1 φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ - ∫ x, φ x ∂ν ≤ wasserstein1 μ ν :=
  le_csSup (wasserstein1_set_bddAbove x₀ hμ hν) ⟨φ, hlip, hφμ, hφν, rfl⟩

lemma wasserstein1_comm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : wasserstein1 μ ν = wasserstein1 ν μ := by
  unfold wasserstein1
  congr 1
  ext t
  constructor <;> rintro ⟨φ, hlip, h1, h2, rfl⟩
  · refine ⟨fun x => -φ x, ?_, h2.neg, h1.neg, ?_⟩
    · intro x y; simpa [edist_neg_neg] using hlip x y
    · rw [integral_neg, integral_neg]; ring
  · refine ⟨fun x => -φ x, ?_, h2.neg, h1.neg, ?_⟩
    · intro x y; simpa [edist_neg_neg] using hlip x y
    · rw [integral_neg, integral_neg]; ring

/-- To bound `W_1(μ, ν) ≤ C`, it suffices to bound `∫ φ dμ - ∫ φ dν ≤ C` for every
`1`-Lipschitz `φ` with `φ x₀ = 0`. -/
lemma wasserstein1_le_of_centered {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : X) {C : ℝ}
    (hC : ∀ φ : X → ℝ, LipschitzWith 1 φ → φ x₀ = 0 →
      Integrable φ μ → Integrable φ ν → ∫ x, φ x ∂μ - ∫ x, φ x ∂ν ≤ C) :
    wasserstein1 μ ν ≤ C := by
  refine csSup_le (wasserstein1_set_nonempty μ ν) ?_
  rintro t ⟨φ, hlip, hφμ, hφν, rfl⟩
  let ψ : X → ℝ := fun x => φ x - φ x₀
  have hlip' : LipschitzWith 1 ψ := by
    intro x y
    simpa [ψ, edist_sub_right] using hlip x y
  have h0 : ψ x₀ = 0 := sub_self _
  have hψμ : Integrable ψ μ := hφμ.sub (integrable_const _)
  have hψν : Integrable ψ ν := hφν.sub (integrable_const _)
  have heq : ∫ x, φ x ∂μ - ∫ x, φ x ∂ν = ∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν := by
    dsimp only [ψ]
    rw [integral_sub hφμ (integrable_const _), integral_sub hφν (integrable_const _),
      integral_const, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  rw [heq]
  exact hC ψ hlip' h0 hψμ hψν

/-- Every `1`-Lipschitz function is integrable against a probability measure with finite first moment. -/
lemma integrable_of_lipschitzWith_one {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {x₀ : X} (hμ : Integrable (fun x => dist x x₀) μ)
    {φ : X → ℝ} (hlip : LipschitzWith 1 φ) : Integrable φ μ := by
  refine Integrable.mono' (hμ.add (integrable_const |φ x₀|)) hlip.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have h1 : |φ x - φ x₀| ≤ dist x x₀ := by simpa [Real.dist_eq] using hlip.dist_le_mul x x₀
  linarith [abs_sub_abs_le_abs_sub (φ x) (φ x₀)]

/-- Triangle inequality for `W_1`. -/
lemma wasserstein1_triangle {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ ν ρ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (x₀ : X) (hμ : Integrable (fun x => dist x x₀) μ)
    (hν : Integrable (fun x => dist x x₀) ν) (hρ : Integrable (fun x => dist x x₀) ρ) :
    wasserstein1 μ ρ ≤ wasserstein1 μ ν + wasserstein1 ν ρ := by
  refine csSup_le (wasserstein1_set_nonempty μ ρ) ?_
  rintro t ⟨φ, hlip, hφμ, hφρ, rfl⟩
  have hφν : Integrable φ ν := integrable_of_lipschitzWith_one hν hlip
  have h1 := le_wasserstein1 x₀ hμ hν hlip hφμ hφν
  have h2 := le_wasserstein1 x₀ hν hρ hlip hφν hφρ
  linarith

/-- Pushforward of `W_1` by a `K`-Lipschitz map `F : X → Y`:
`W_1(F_# μ, F_# ν) ≤ K * W_1(μ, ν)`. -/
theorem wasserstein1_map_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x₀ : X) (hμ : Integrable (fun x => dist x x₀) μ) (hν : Integrable (fun x => dist x x₀) ν)
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) {F : X → Y} (hF : LipschitzWith K F) :
    wasserstein1 (Measure.map F μ) (Measure.map F ν) ≤ (K : ℝ) * wasserstein1 μ ν := by
  have : IsProbabilityMeasure (Measure.map F μ) :=
    ⟨by rw [Measure.map_apply hF.continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (Measure.map F ν) :=
    ⟨by rw [Measure.map_apply hF.continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine csSup_le (wasserstein1_set_nonempty _ _) ?_
  rintro t ⟨φ, hlip, hφμ, hφν, rfl⟩
  rw [integral_map hF.continuous.measurable.aemeasurable hlip.continuous.aestronglyMeasurable,
    integral_map hF.continuous.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
  let ψ : X → ℝ := fun x => (K : ℝ)⁻¹ * φ (F x)
  have hlip_ψ : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    simp only [ψ, NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hK)]
    have h1 : |φ (F x₁) - φ (F x₂)| ≤ dist (F x₁) (F x₂) := by
      simpa [Real.dist_eq] using hlip.dist_le_mul (F x₁) (F x₂)
    have h2 : dist (F x₁) (F x₂) ≤ (K : ℝ) * dist x₁ x₂ := hF.dist_le_mul x₁ x₂
    calc (K : ℝ)⁻¹ * |φ (F x₁) - φ (F x₂)|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist x₁ x₂) := by gcongr; exact le_trans h1 h2
      _ = dist x₁ x₂ := by field_simp [hK.ne']
  have hψμ : Integrable ψ μ := integrable_of_lipschitzWith_one hμ hlip_ψ
  have hψν : Integrable ψ ν := integrable_of_lipschitzWith_one hν hlip_ψ
  have hle := le_wasserstein1 x₀ hμ hν hlip_ψ hψμ hψν
  have heq : ∫ x, φ (F x) ∂μ - ∫ x, φ (F x) ∂ν = (K : ℝ) * (∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν) := by
    dsimp only [ψ]
    rw [integral_const_mul, integral_const_mul]
    field_simp [hK.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_left hle hK.le

/-! ### Part 3: Empirical & Shell-Smeared Measures and Lemma 2.2 Lower Bound -/

lemma empiricalMeasure_isProbabilityMeasure {N : ℕ} (hN : 0 < N) (y : Fin N → R3) :
    IsProbabilityMeasure (empiricalMeasure y) := by
  constructor
  unfold empiricalMeasure
  rw [smul_apply, smul_eq_mul]
  have hsum_apply : ∀ (s : Finset (Fin N)) (A : Set R3),
      (∑ i ∈ s, Measure.dirac (y i)) A = ∑ i ∈ s, (Measure.dirac (y i)) A := by
    intro s A
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
  rw [hsum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

lemma integral_empiricalMeasure {N : ℕ} (_hN : 0 < N) (y : Fin N → R3) (f : R3 → ℝ) :
    ∫ x, f x ∂empiricalMeasure y = (N : ℝ)⁻¹ * ∑ i : Fin N, f (y i) := by
  unfold empiricalMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable f (Measure.dirac (y i)) :=
    fun i _ => integrable_dirac (by simp)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_dirac]

lemma integrable_empiricalMeasure {N : ℕ} (hN : 0 < N) (y : Fin N → R3) (f : R3 → ℝ) :
    Integrable f (empiricalMeasure y) := by
  unfold empiricalMeasure
  have hfin : ((N : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')
  refine Integrable.smul_measure ?_ hfin
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_dirac (by simp)

lemma integrable_ballMeasure_dist_zero {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : R3 => dist x 0) (ballMeasure R) := by
  have := ballMeasure_isProbabilityMeasure hR
  refine Integrable.mono' (integrable_const R)
    (continuous_id.dist continuous_const).aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂ballMeasure R, ‖x‖ < R := by
    unfold ballMeasure ballDensity
    have hd : Measurable (fun x : R3 => ENNReal.ofReal
        (if ‖x‖ < R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0)) :=
      ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const)
    rw [ae_withDensity_iff hd]
    refine Filter.Eventually.of_forall fun x hx => ?_
    by_contra hnot; simp [hnot] at hx
  filter_upwards [hae] with x hx
  simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hx.le

/-- **Lemma 2.2 (Lower bound)**: For every configuration `y : Fin N → R3`,
`(3 / 4) * R * h ≤ W_1(ν_N, φ_R)`. -/
theorem static_transport_lower {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (y : Fin N → R3) :
    (3 / 4 : ℝ) * R * hScale N ≤ wasserstein1 (empiricalMeasure y) (ballMeasure R) := by
  have := empiricalMeasure_isProbabilityMeasure hN y
  have := ballMeasure_isProbabilityMeasure hR
  have hμ1 : Integrable (fun x : R3 => dist x 0) (empiricalMeasure y) :=
    integrable_empiricalMeasure hN y _
  have hν1 : Integrable (fun x : R3 => dist x 0) (ballMeasure R) :=
    integrable_ballMeasure_dist_zero hR
  rw [wasserstein1_comm]
  let S : Set R3 := Set.range y
  let φ : R3 → ℝ := fun x => Metric.infDist x S
  have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x₁ x₂ => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    dsimp only [φ]
    constructor
    · linarith [Metric.infDist_le_infDist_add_dist (x := x₂) (y := x₁) (s := S), dist_comm x₁ x₂]
    · linarith [Metric.infDist_le_infDist_add_dist (x := x₁) (y := x₂) (s := S)]
  have hφ_ball : Integrable φ (ballMeasure R) := integrable_of_lipschitzWith_one hν1 hlip
  have hφ_emp : Integrable φ (empiricalMeasure y) := integrable_empiricalMeasure hN y φ
  have hzero : ∫ x, φ x ∂empiricalMeasure y = 0 := by
    rw [integral_empiricalMeasure hN y φ]
    have hpt : ∀ i : Fin N, φ (y i) = 0 := fun i =>
      Metric.infDist_zero_of_mem ⟨i, rfl⟩
    simp [hpt]
  have hle_W1 := le_wasserstein1 (0 : R3) hν1 hμ1 hlip hφ_ball hφ_emp
  rw [hzero, sub_zero] at hle_W1
  -- Layer-cake bound: ∫ φ d(ballMeasure R) ≥ ∫_{s=0}^{Rh} (1 - N (s/R)³) ds = (3/4) R h
  have hRh_pos : 0 < R * hScale N := mul_pos hR (hScale_pos hN)
  have hmass_tail : ∀ s : ℝ, 0 < s →
      1 - (N : ℝ) * (s / R) ^ 3 ≤ ((ballMeasure R) {x : R3 | s < φ x}).toReal := by
    intro s hs
    have hmeas_gt : MeasurableSet {x : R3 | s < φ x} :=
      (isOpen_lt continuous_const hlip.continuous).measurableSet
    have hmeas_le : MeasurableSet {x : R3 | φ x ≤ s} :=
      (isClosed_le hlip.continuous continuous_const).measurableSet
    have hcompl : {x : R3 | s < φ x} = {x : R3 | φ x ≤ s}ᶜ := by
      ext x; simp [not_le]
    have hprob : ((ballMeasure R) {x : R3 | s < φ x}).toReal =
        1 - ((ballMeasure R) {x : R3 | φ x ≤ s}).toReal := by
      rw [hcompl, prob_compl_eq_one_sub hmeas_le,
        ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [hprob]
    suffices hle_mass : ((ballMeasure R) {x : R3 | φ x ≤ s}).toReal ≤ (N : ℝ) * (s / R) ^ 3 by
      linarith
    have hsub : {x : R3 | φ x ≤ s} ⊆ ⋃ i : Fin N, Metric.closedBall (y i) s := by
      intro x hx
      have hne : S.Nonempty := ⟨y ⟨0, hN⟩, ⟨⟨0, hN⟩, rfl⟩⟩
      have hfin : Set.Finite S := Set.finite_range y
      obtain ⟨z, hzS, hdist⟩ := hfin.isClosed.exists_infDist_eq_dist hne x
      obtain ⟨i, rfl⟩ := hzS
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [Metric.mem_closedBall]
      change φ x ≤ s at hx
      dsimp only [φ] at hx
      linarith [hdist, hx]
    have hball_meas : ∀ i : Fin N,
        (ballMeasure R) (Metric.closedBall (y i) s) ≤
          ENNReal.ofReal ((s / R) ^ 3) := by
      intro i
      unfold ballMeasure
      rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      have hbd : ∀ x : R3, ENNReal.ofReal (ballDensity R x) ≤
          ENNReal.ofReal (((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹) := fun x => by
        unfold ballDensity
        split_ifs
        · exact le_rfl
        · exact ENNReal.ofReal_le_ofReal (by positivity)
      calc ∫⁻ x in Metric.closedBall (y i) s, ENNReal.ofReal (ballDensity R x)
          ≤ ∫⁻ _ in Metric.closedBall (y i) s,
              ENNReal.ofReal (((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹) :=
            setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x _ => hbd x
        _ = ENNReal.ofReal (((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹) *
              volume (Metric.closedBall (y i) s) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal ((s / R) ^ 3) := by
            have hvol : volume (Metric.closedBall (y i) s) =
                ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * s ^ 3) := by
              rw [EuclideanSpace.volume_closedBall (ι := Fin 3) (y i) s]
              simp only [Fintype.card_fin, Nat.cast_ofNat]
              have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
                rw [Real.Gamma_add_one (by norm_num),
                  show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
                  Real.Gamma_one_half_eq]
                ring
              rw [hG, ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hpi3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
                rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt Real.pi_pos.le]
              rw [hpi3]
              have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              field_simp [hsq_ne]
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hR.ne', hpi]
    have hunion : (ballMeasure R) {x : R3 | φ x ≤ s} ≤ ENNReal.ofReal ((N : ℝ) * (s / R) ^ 3) := by
      calc (ballMeasure R) {x : R3 | φ x ≤ s}
          ≤ (ballMeasure R) (⋃ i : Fin N, Metric.closedBall (y i) s) := measure_mono hsub
        _ ≤ ∑ i : Fin N, (ballMeasure R) (Metric.closedBall (y i) s) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin N, ENNReal.ofReal ((s / R) ^ 3) := Finset.sum_le_sum fun i _ => hball_meas i
        _ = (N : ℝ≥0∞) * ENNReal.ofReal ((s / R) ^ 3) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((N : ℝ) * (s / R) ^ 3) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    calc ((ballMeasure R) {x : R3 | φ x ≤ s}).toReal
        ≤ (ENNReal.ofReal ((N : ℝ) * (s / R) ^ 3)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hunion
      _ = (N : ℝ) * (s / R) ^ 3 := ENNReal.toReal_ofReal (by positivity)
  -- Layer-cake formula: ∫ φ d(ballMeasure R) = ∫ s in Ioi 0, ((ballMeasure R) {s < φ}).toReal
  have hlayer : ∫ x, φ x ∂ballMeasure R =
      ∫ s in Set.Ioi (0 : ℝ), ((ballMeasure R) {x : R3 | s < φ x}).toReal := by
    have hnonneg : ∀ x : R3, 0 ≤ φ x := fun _ => Metric.infDist_nonneg
    have h1 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae (μ := ballMeasure R)
      (Filter.Eventually.of_forall hnonneg) hlip.continuous.aestronglyMeasurable
    have h2 := MeasureTheory.lintegral_eq_lintegral_meas_lt (ballMeasure R)
      (Filter.Eventually.of_forall hnonneg) hlip.continuous.aemeasurable
    have hmeas_tail : Measurable (fun s : ℝ => ((ballMeasure R) {x : R3 | s < φ x}).toReal) := by
      have hanti : Antitone (fun s : ℝ => ((ballMeasure R) {x : R3 | s < φ x}).toReal) := by
        intro a b hab
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => lt_of_le_of_lt hab hx)
      exact hanti.measurable
    have hint_tail : IntegrableOn (fun s : ℝ => ((ballMeasure R) {x : R3 | s < φ x}).toReal)
        (Set.Ioi 0) volume := by
      refine ⟨hmeas_tail.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hpt : ∀ s : ℝ, ‖((ballMeasure R) {x : R3 | s < φ x}).toReal‖ₑ =
          (ballMeasure R) {x : R3 | s < φ x} := fun s => by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hpt]
      rw [← h2]
      have hfin := hφ_ball.2
      rw [HasFiniteIntegral] at hfin
      simpa [Real.eNorm_eq_ofReal (hnonneg _)] using hfin
    rw [h1, h2]
    have h3 := ofReal_integral_eq_lintegral_ofReal hint_tail
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    have h4 : ∀ s : ℝ, ENNReal.ofReal ((ballMeasure R) {x : R3 | s < φ x}).toReal =
        (ballMeasure R) {x : R3 | s < φ x} := fun s =>
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    simp_rw [h4] at h3
    rw [← h3, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hlayer_ge : ∫ s in (0 : ℝ)..(R * hScale N), (1 - (N : ℝ) * (s / R) ^ 3) ≤
      ∫ x, φ x ∂ballMeasure R := by
    rw [hlayer, intervalIntegral.integral_of_le hRh_pos.le]
    have hsub : Set.Ioc (0 : ℝ) (R * hScale N) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
    have hint_tail : IntegrableOn (fun s : ℝ => ((ballMeasure R) {x : R3 | s < φ x}).toReal)
        (Set.Ioi 0) volume := by
      have hanti : Antitone (fun s : ℝ => ((ballMeasure R) {x : R3 | s < φ x}).toReal) := by
        intro a b hab
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => lt_of_le_of_lt hab hx)
      refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnonneg : ∀ x : R3, 0 ≤ φ x := fun _ => Metric.infDist_nonneg
      have hpt : ∀ s : ℝ, ‖((ballMeasure R) {x : R3 | s < φ x}).toReal‖ₑ =
          (ballMeasure R) {x : R3 | s < φ x} := fun s => by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hpt]
      rw [← MeasureTheory.lintegral_eq_lintegral_meas_lt (ballMeasure R)
        (Filter.Eventually.of_forall hnonneg) hlip.continuous.aemeasurable]
      have hfin := hφ_ball.2
      rw [HasFiniteIntegral] at hfin
      simpa [Real.eNorm_eq_ofReal (hnonneg _)] using hfin
    have hcont_poly : Continuous (fun s : ℝ => 1 - (N : ℝ) * (s / R) ^ 3) := by fun_prop
    calc ∫ s in Set.Ioc (0 : ℝ) (R * hScale N), (1 - (N : ℝ) * (s / R) ^ 3)
        ≤ ∫ s in Set.Ioc (0 : ℝ) (R * hScale N), ((ballMeasure R) {x : R3 | s < φ x}).toReal := by
          refine setIntegral_mono_on (hcont_poly.integrableOn_Ioc) (hint_tail.mono_set hsub)
            measurableSet_Ioc fun s hs => hmass_tail s hs.1
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), ((ballMeasure R) {x : R3 | s < φ x}).toReal :=
          setIntegral_mono_set hint_tail
            (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
            (Filter.Eventually.of_forall hsub)
  have heval : ∫ s in (0 : ℝ)..(R * hScale N), (1 - (N : ℝ) * (s / R) ^ 3) =
      (3 / 4 : ℝ) * R * hScale N := by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => t - (N : ℝ) / (4 * R ^ 3) * t ^ 4)
        (1 - (N : ℝ) * (s / R) ^ 3) s := fun s => by
      have h0 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
      have h1 : HasDerivAt (fun t : ℝ => (N : ℝ) / (4 * R ^ 3) * t ^ 4)
          ((N : ℝ) / (4 * R ^ 3) * (4 * s ^ 3)) s := by
        simpa using (hasDerivAt_pow 4 s).const_mul ((N : ℝ) / (4 * R ^ 3))
      have h2 := h0.fun_sub h1
      convert h2 using 1
      field_simp [hR.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      ((by fun_prop : Continuous fun s : ℝ => 1 - (N : ℝ) * (s / R) ^ 3).intervalIntegrable 0 (R * hScale N))]
    have hh3 : (hScale N) ^ 3 = (N : ℝ)⁻¹ := hScale_cube hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hpow4 : (R * hScale N) ^ 4 = R ^ 4 * (N : ℝ)⁻¹ * hScale N := by
      calc (R * hScale N) ^ 4 = R ^ 4 * (hScale N) ^ 3 * hScale N := by ring
        _ = R ^ 4 * (N : ℝ)⁻¹ * hScale N := by rw [hh3]
    rw [hpow4]
    field_simp [hR.ne', hN_ne]
    ring
  linarith

/-! ### Part 4: Shell-Smeared Measure and Lemma 2.2 Upper Bound -/

/-- Shell-smeared empirical measure `ν_N * σ_a = (1/N) ∑_i (y_i + ·)_# σ_a`. -/
noncomputable def shellSmeared {N : ℕ} (y : Fin N → R3) (a : ℝ) : Measure R3 :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.map (fun u : R3 => y i + u) (shellMeasure a)

lemma shellSmeared_isProbabilityMeasure {N : ℕ} (hN : 0 < N) (y : Fin N → R3) (a : ℝ) :
    IsProbabilityMeasure (shellSmeared y a) := by
  constructor
  unfold shellSmeared
  rw [smul_apply, smul_eq_mul]
  have hsum : ∀ (s : Finset (Fin N)) (A : Set R3),
      (∑ i ∈ s, Measure.map (fun u : R3 => y i + u) (shellMeasure a)) A =
        ∑ i ∈ s, Measure.map (fun u : R3 => y i + u) (shellMeasure a) A := by
    intro s A
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
  rw [hsum]
  have hone : ∀ i : Fin N, Measure.map (fun u : R3 => y i + u) (shellMeasure a) Set.univ = 1 := fun i => by
    have := shellMeasure_isProbabilityMeasure a
    rw [Measure.map_apply (measurable_const_add (y i)) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

lemma integral_shellSmeared {N : ℕ} (_hN : 0 < N) (y : Fin N → R3) (a : ℝ)
    {f : R3 → ℝ} (hf : ∀ i : Fin N, Integrable f (Measure.map (fun u : R3 => y i + u) (shellMeasure a))) :
    ∫ x : R3, f x ∂shellSmeared y a =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ u : R3, f (y i + u) ∂shellMeasure a := by
  unfold shellSmeared
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun i _ => hf i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_map (measurable_const_add (y i)).aemeasurable (hf i).aestronglyMeasurable

lemma integrable_shellSmeared_iff {N : ℕ} (hN : 0 < N) (y : Fin N → R3) (a : ℝ) {f : R3 → ℝ} :
    Integrable f (shellSmeared y a) ↔
      ∀ i : Fin N, Integrable f (Measure.map (fun u : R3 => y i + u) (shellMeasure a)) := by
  unfold shellSmeared
  have hfin : ((N : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hne0 : ((N : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  constructor
  · intro h i
    have hsum : Integrable f (∑ j : Fin N, Measure.map (fun u : R3 => y j + u) (shellMeasure a)) := by
      have h1 := h.smul_measure (c := (N : ℝ≥0∞)) (ENNReal.natCast_ne_top N)
      rwa [smul_smul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N),
        one_smul] at h1
    exact (integrable_finsetSum_measure.mp hsum) i (Finset.mem_univ i)
  · intro h
    exact (integrable_finsetSum_measure.mpr fun i _ => h i).smul_measure hfin

/-- `‖u‖ = a` almost everywhere under `shellMeasure a` (`a > 0`). -/
lemma shellMeasure_ae_norm_eq {a : ℝ} (ha : 0 < a) :
    ∀ᵐ u : R3 ∂shellMeasure a, ‖u‖ = a := by
  unfold shellMeasure
  have hm : MeasurableSet {u : R3 | ‖u‖ = a} := isClosed_eq continuous_norm continuous_const |>.measurableSet
  rw [ae_map_iff (measurable_smul_sphere a).aemeasurable hm]
  refine Filter.Eventually.of_forall fun u => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp u.2, mul_one]

/-- First moment of `shellMeasure a` vanishes: `∫ u, ⟪z, u⟫ ∂σ_a = 0`. -/
lemma integral_shellMeasure_inner_eq_zero {a : ℝ} (ha : 0 < a) (z : R3) :
    ∫ u : R3, ⟪z, u⟫ ∂shellMeasure a = 0 := by
  have := shellMeasure_isProbabilityMeasure a
  have hneg : Measure.map (fun u : R3 => -u) (shellMeasure a) = shellMeasure a := by
    have h := shellMeasure_map_linearIsometryEquiv a (LinearIsometryEquiv.neg ℝ)
    simpa using h
  have hcont : Continuous (fun u : R3 => ⟪z, u⟫) := continuous_const.inner continuous_id
  have hint : Integrable (fun u : R3 => ⟪z, u⟫) (shellMeasure a) := by
    refine Integrable.mono' (integrable_const (‖z‖ * a)) hcont.aestronglyMeasurable ?_
    filter_upwards [shellMeasure_ae_norm_eq ha] with u hu
    rw [Real.norm_eq_abs]
    calc |⟪z, u⟫| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
      _ = ‖z‖ * a := by rw [hu]
  have hsym : ∫ u : R3, ⟪z, u⟫ ∂shellMeasure a = -(∫ u : R3, ⟪z, u⟫ ∂shellMeasure a) := by
    calc ∫ u : R3, ⟪z, u⟫ ∂shellMeasure a
        = ∫ u : R3, ⟪z, u⟫ ∂(Measure.map (fun u : R3 => -u) (shellMeasure a)) := by rw [hneg]
      _ = ∫ u : R3, ⟪z, -u⟫ ∂shellMeasure a :=
          integral_map continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable
      _ = ∫ u : R3, -⟪z, u⟫ ∂shellMeasure a := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => inner_neg_right z u)
      _ = -(∫ u : R3, ⟪z, u⟫ ∂shellMeasure a) := integral_neg _
  linarith

/-- Pairwise shell-shell Coulomb interaction: jointly integrable, bounded by `a⁻¹`,
and for `z ≠ 0` bounded by `coulombG z`. -/
lemma shell_shell_coulombG {a : ℝ} (ha : 0 < a) (z : R3) :
    Integrable (fun p : R3 × R3 => coulombG ((z + p.1) - p.2)) ((shellMeasure a).prod (shellMeasure a)) ∧
    ∫ p : R3 × R3, coulombG ((z + p.1) - p.2) ∂((shellMeasure a).prod (shellMeasure a)) ≤ a⁻¹ ∧
    (z ≠ 0 → ∫ p : R3 × R3, coulombG ((z + p.1) - p.2) ∂((shellMeasure a).prod (shellMeasure a)) ≤ coulombG z) := by
  have := shellMeasure_isProbabilityMeasure a
  have hm : Measurable (fun p : R3 × R3 => coulombG ((z + p.1) - p.2)) :=
    measurable_coulombG.comp ((measurable_const.add measurable_fst).sub measurable_snd)
  have hinner_val : ∀ v : R3, ∫ u : R3, coulombG ((z + u) - v) ∂shellMeasure a = (max ‖z - v‖ a)⁻¹ := fun v => by
    have hrew : (fun u : R3 => coulombG ((z + u) - v)) = fun u => coulombG ((v - z) - u) := by
      ext u
      have hsub : (z + u) - v = -((v - z) - u) := by abel
      rw [hsub, coulombG_neg]
    rw [hrew, integral_shellMeasure_coulombG ha (v - z), norm_sub_rev]
  have hinner_lint : ∀ v : R3,
      ∫⁻ u : R3, ENNReal.ofReal (coulombG ((z + u) - v)) ∂shellMeasure a =
        ENNReal.ofReal ((max ‖z - v‖ a)⁻¹) := fun v => by
    have hrew : (fun u : R3 => coulombG ((z + u) - v)) = fun u => coulombG ((v - z) - u) := by
      ext u
      have hsub : (z + u) - v = -((v - z) - u) := by abel
      rw [hsub, coulombG_neg]
    have hint_u : Integrable (fun u : R3 => coulombG ((z + u) - v)) (shellMeasure a) := by
      rw [hrew]; exact integrable_shellMeasure_coulombG ha (v - z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Filter.Eventually.of_forall fun _ => coulombG_nonneg _),
      hinner_val v]
  have hjoint : Integrable (fun p : R3 × R3 => coulombG ((z + p.1) - p.2))
      ((shellMeasure a).prod (shellMeasure a)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ p : R3 × R3, ‖coulombG ((z + p.1) - p.2)‖ₑ = ENNReal.ofReal (coulombG ((z + p.1) - p.2)) :=
      fun p => Real.eNorm_eq_ofReal (coulombG_nonneg _)
    simp_rw [hpt]
    have hm_e : Measurable (fun p : R3 × R3 => ENNReal.ofReal (coulombG ((z + p.1) - p.2))) :=
      ENNReal.measurable_ofReal.comp hm
    rw [lintegral_prod_symm _ hm_e.aemeasurable]
    simp_rw [hinner_lint]
    have hle : ∀ v : R3, ENNReal.ofReal ((max ‖z - v‖ a)⁻¹) ≤ ENNReal.ofReal a⁻¹ := fun v =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ ha (le_max_right _ _))
    calc ∫⁻ v : R3, ENNReal.ofReal ((max ‖z - v‖ a)⁻¹) ∂shellMeasure a
        ≤ ∫⁻ _v : R3, ENNReal.ofReal a⁻¹ ∂shellMeasure a := lintegral_mono hle
      _ = ENNReal.ofReal a⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hswap : ∫ p : R3 × R3, coulombG ((z + p.1) - p.2) ∂((shellMeasure a).prod (shellMeasure a)) =
      ∫ v : R3, (max ‖z - v‖ a)⁻¹ ∂shellMeasure a := by
    rw [integral_prod_symm _ hjoint]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner_val)
  have hcont_m : Continuous (fun v : R3 => (max ‖z - v‖ a)⁻¹) :=
    ((continuous_const.sub continuous_id).norm.max continuous_const).inv₀ fun v =>
      (lt_of_lt_of_le ha (le_max_right _ _)).ne'
  have hint_m : Integrable (fun v : R3 => (max ‖z - v‖ a)⁻¹) (shellMeasure a) :=
    Integrable.mono' (integrable_const a⁻¹) hcont_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_trans ha.le (le_max_right _ _)))]
        exact inv_anti₀ ha (le_max_right _ _))
  refine ⟨hjoint, ?_, ?_⟩
  · rw [hswap]
    calc ∫ v : R3, (max ‖z - v‖ a)⁻¹ ∂shellMeasure a
        ≤ ∫ _v : R3, a⁻¹ ∂shellMeasure a :=
          integral_mono hint_m (integrable_const a⁻¹) fun v => inv_anti₀ ha (le_max_right _ _)
      _ = a⁻¹ := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  · intro hz
    rw [hswap]
    have hae_ne : ∀ᵐ v : R3 ∂shellMeasure a, v ≠ z := by
      rw [ae_iff]
      have hset : {v : R3 | ¬ v ≠ z} = {z} := by ext v; simp
      rw [hset]
      exact shellMeasure_singleton_zero ha z
    have hpt_le : ∀ᵐ v : R3 ∂shellMeasure a, (max ‖z - v‖ a)⁻¹ ≤ coulombG (z - v) := by
      filter_upwards [hae_ne] with v hv
      have hne : z - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      have hpos : 0 < ‖z - v‖ := norm_pos_iff.mpr hne
      unfold coulombG
      exact inv_anti₀ hpos (le_max_left _ _)
    calc ∫ v : R3, (max ‖z - v‖ a)⁻¹ ∂shellMeasure a
        ≤ ∫ v : R3, coulombG (z - v) ∂shellMeasure a :=
          integral_mono_ae hint_m (integrable_shellMeasure_coulombG ha z) hpt_le
      _ = (max ‖z‖ a)⁻¹ := integral_shellMeasure_coulombG ha z
      _ ≤ ‖z‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hz) (le_max_left _ _)
      _ = coulombG z := rfl

lemma shellSmeared_hasFiniteCoulombEnergy {N : ℕ} (hN : 0 < N) (y : Fin N → R3) {a : ℝ} (ha : 0 < a) :
    HasFiniteCoulombEnergy (shellSmeared y a) where
  isFinite := by
    have := shellSmeared_isProbabilityMeasure hN y a
    infer_instance
  singleton_zero := fun z => by
    unfold shellSmeared
    rw [smul_apply, smul_eq_mul]
    have hsum : ∀ (s : Finset (Fin N)) (A : Set R3),
        (∑ i ∈ s, Measure.map (fun u : R3 => y i + u) (shellMeasure a)) A =
          ∑ i ∈ s, Measure.map (fun u : R3 => y i + u) (shellMeasure a) A := by
      intro s A
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
    rw [hsum]
    have hzero : ∀ i : Fin N, Measure.map (fun u : R3 => y i + u) (shellMeasure a) {z} = 0 := fun i => by
      rw [Measure.map_apply (measurable_const_add (y i)) (measurableSet_singleton z)]
      have hpre : (fun u : R3 => y i + u) ⁻¹' {z} = {z - y i} := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h; rw [← h]; abel
        · intro h; rw [h]; abel
      rw [hpre]
      exact shellMeasure_singleton_zero ha (z - y i)
    simp [hzero]
  integrable_self := by
    have := shellSmeared_isProbabilityMeasure hN y a
    have := shellMeasure_isProbabilityMeasure a
    have hm : Measurable (fun p : R3 × R3 => coulombG (p.1 - p.2)) :=
      measurable_coulombG.comp (measurable_fst.sub measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ p : R3 × R3, ‖coulombG (p.1 - p.2)‖ₑ = ENNReal.ofReal (coulombG (p.1 - p.2)) :=
      fun p => Real.eNorm_eq_ofReal (coulombG_nonneg _)
    simp_rw [hpt]
    have hinner : ∀ x : R3, ∫⁻ z : R3, ENNReal.ofReal (coulombG (x - z)) ∂shellSmeared y a ≤ ENNReal.ofReal a⁻¹ := fun x => by
      unfold shellSmeared
      rw [lintegral_smul_measure, lintegral_finsetSum_measure]
      have hterm : ∀ i : Fin N,
          ∫⁻ z : R3, ENNReal.ofReal (coulombG (x - z)) ∂(Measure.map (fun u : R3 => y i + u) (shellMeasure a)) ≤
            ENNReal.ofReal a⁻¹ := fun i => by
        have hm_x : Measurable (fun z : R3 => ENNReal.ofReal (coulombG (x - z))) :=
          ENNReal.measurable_ofReal.comp (measurable_coulombG_sub x)
        rw [lintegral_map hm_x (measurable_const_add (y i))]
        have hrew : (fun u : R3 => ENNReal.ofReal (coulombG (x - (y i + u)))) =
            fun u => ENNReal.ofReal (coulombG ((x - y i) - u)) := funext fun u => by congr 2; abel
        rw [hrew, ← ofReal_integral_eq_lintegral_ofReal (integrable_shellMeasure_coulombG ha (x - y i))
          (Filter.Eventually.of_forall fun _ => coulombG_nonneg _), integral_shellMeasure_coulombG ha (x - y i)]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha (le_max_right _ _))
      calc ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N,
            ∫⁻ z : R3, ENNReal.ofReal (coulombG (x - z)) ∂(Measure.map (fun u : R3 => y i + u) (shellMeasure a))
          ≤ ((N : ℝ≥0∞)⁻¹) • ∑ _i : Fin N, ENNReal.ofReal a⁻¹ := by
            rw [smul_eq_mul, smul_eq_mul]
            gcongr with i _
            exact hterm i
        _ = ENNReal.ofReal a⁻¹ := by
            rw [smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul]
    have hm_e : Measurable (fun p : R3 × R3 => ENNReal.ofReal (coulombG (p.1 - p.2))) :=
      ENNReal.measurable_ofReal.comp hm
    rw [lintegral_prod _ hm_e.aemeasurable]
    calc ∫⁻ x : R3, (∫⁻ z : R3, ENNReal.ofReal (coulombG (x - z)) ∂shellSmeared y a) ∂shellSmeared y a
        ≤ ∫⁻ _x : R3, ENNReal.ofReal a⁻¹ ∂shellSmeared y a := lintegral_mono hinner
      _ = ENNReal.ofReal a⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Upper bound on the confined Coulomb energy of `shellSmeared y a`:
`E(ν_N * σ_a) ≤ E_N(y) + 1 / (2 N a) + a² / (2 R³)`. -/
theorem contEnergy_shellSmeared_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {y : Fin N → R3} (hy : Function.Injective y) {a : ℝ} (ha : 0 < a) :
    contEnergy R (shellSmeared y a) ≤ energyN R y + (2 * (N : ℝ) * a)⁻¹ + a ^ 2 / (2 * R ^ 3) := by
  have := shellSmeared_isProbabilityMeasure hN y a
  have := shellMeasure_isProbabilityMeasure a
  have hfin := shellSmeared_hasFiniteCoulombEnergy hN y ha
  -- Step 1: Second moment: ∫ ‖x‖² d(ν_N * σ_a) = (1/N) ∑_i ‖y_i‖² + a²
  have hM2 : ∫ x : R3, ‖x‖ ^ 2 ∂shellSmeared y a = (N : ℝ)⁻¹ * (∑ i : Fin N, ‖y i‖ ^ 2) + a ^ 2 := by
    have hint_i : ∀ i : Fin N, Integrable (fun x : R3 => ‖x‖ ^ 2)
        (Measure.map (fun u : R3 => y i + u) (shellMeasure a)) := fun i => by
      have hmeas_sq : AEStronglyMeasurable (fun x : R3 => ‖x‖ ^ 2)
          (Measure.map (fun u : R3 => y i + u) (shellMeasure a)) :=
        (continuous_norm.pow 2).aestronglyMeasurable
      rw [integrable_map_measure hmeas_sq (measurable_const_add (y i)).aemeasurable]
      refine Integrable.mono' (integrable_const ((‖y i‖ + a) ^ 2))
        ((continuous_const.add continuous_id).norm.pow 2).aestronglyMeasurable ?_
      filter_upwards [shellMeasure_ae_norm_eq ha] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (by linarith [norm_add_le (y i) u, hu])
    rw [integral_shellSmeared hN y a hint_i]
    have heval_i : ∀ i : Fin N, ∫ u : R3, ‖y i + u‖ ^ 2 ∂shellMeasure a = ‖y i‖ ^ 2 + a ^ 2 := fun i => by
      have hexp : (fun u : R3 => ‖y i + u‖ ^ 2) = fun u => (‖y i‖ ^ 2 + 2 * ⟪y i, u⟫) + ‖u‖ ^ 2 := by
        ext u; rw [norm_add_sq_real]
      have hint_in : Integrable (fun u : R3 => 2 * ⟪y i, u⟫) (shellMeasure a) := by
        refine Integrable.mono' (integrable_const (2 * (‖y i‖ * a)))
          (continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable ?_
        filter_upwards [shellMeasure_ae_norm_eq ha] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |⟪y i, u⟫| ≤ ‖y i‖ * a := by
          calc |⟪y i, u⟫| ≤ ‖y i‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ = ‖y i‖ * a := by rw [hu]
        linarith
      have h01 : Integrable (fun u : R3 => ‖y i‖ ^ 2 + 2 * ⟪y i, u⟫) (shellMeasure a) :=
        (integrable_const _).add hint_in
      rw [hexp, integral_add h01 (integrable_shellMeasure_norm_sq ha),
        integral_add (integrable_const _) hint_in, integral_const, integral_const_mul,
        integral_shellMeasure_inner_eq_zero ha (y i), integral_shellMeasure_norm_sq ha,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, add_zero]
    simp_rw [heval_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN_ne]
  -- Step 2: Coulomb pair bound: coulombPair μ μ ≤ (1/N²) ∑_{i ≠ j} g(y_i - y_j) + 1/(N a)
  have hpair : coulombPair (shellSmeared y a) (shellSmeared y a) ≤
      ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) + ((N : ℝ) * a)⁻¹ := by
    unfold coulombPair
    rw [integral_prod _ hfin.integrable_self]
    have hinner_eval : ∀ x : R3, ∫ z : R3, coulombG (x - z) ∂shellSmeared y a =
        (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ v : R3, coulombG (x - (y j + v)) ∂shellMeasure a := fun x => by
      refine integral_shellSmeared hN y a fun j => ?_
      rw [integrable_map_measure (measurable_coulombG_sub x).aestronglyMeasurable
        (measurable_const_add (y j)).aemeasurable]
      dsimp only [Function.comp_def]
      have hrew : (fun v : R3 => coulombG (x - (y j + v))) = fun v => coulombG ((x - y j) - v) :=
        funext fun v => by congr 1; abel
      rw [hrew]; exact integrable_shellMeasure_coulombG ha (x - y j)
    have houter_int : ∀ i : Fin N, Integrable (fun x : R3 => ∫ z : R3, coulombG (x - z) ∂shellSmeared y a)
        (Measure.map (fun u : R3 => y i + u) (shellMeasure a)) := fun i =>
      (integrable_shellSmeared_iff hN y a).mp hfin.integrable_self.integral_prod_left i
    rw [integral_shellSmeared hN y a houter_int]
    have hterm_i : ∀ i : Fin N,
        ∫ u : R3, (∫ z : R3, coulombG ((y i + u) - z) ∂shellSmeared y a) ∂shellMeasure a ≤
          (N : ℝ)⁻¹ * (a⁻¹ + ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) := fun i => by
      simp_rw [hinner_eval]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint_j : ∀ j : Fin N, Integrable (fun u : R3 => ∫ v : R3, coulombG ((y i + u) - (y j + v)) ∂shellMeasure a)
          (shellMeasure a) := fun j => by
        have hrew : (fun p : R3 × R3 => coulombG ((y i + p.1) - (y j + p.2))) =
            fun p => coulombG (((y i - y j) + p.1) - p.2) := funext fun p => by congr 1; abel
        have hj := (shell_shell_coulombG ha (y i - y j)).1
        rw [← hrew] at hj
        exact hj.integral_prod_left
      have hsum_int : ∀ (s : Finset (Fin N)),
          ∫ u : R3, (∑ j ∈ s, ∫ v : R3, coulombG ((y i + u) - (y j + v)) ∂shellMeasure a) ∂shellMeasure a =
            ∑ j ∈ s, ∫ u : R3, (∫ v : R3, coulombG ((y i + u) - (y j + v)) ∂shellMeasure a) ∂shellMeasure a := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s hb ih =>
          simp_rw [Finset.sum_cons]
          have hs_int : Integrable (fun u : R3 => ∑ j ∈ s, ∫ v : R3, coulombG ((y i + u) - (y j + v)) ∂shellMeasure a) (shellMeasure a) := by
            clear ih hb
            induction s using Finset.cons_induction with
            | empty => simp
            | cons c t hc iht => simp_rw [Finset.sum_cons]; exact (hint_j c).add iht
          rw [integral_add (hint_j b) hs_int, ih]
      rw [hsum_int Finset.univ]
      have hpair_ij : ∀ j : Fin N,
          ∫ u : R3, (∫ v : R3, coulombG ((y i + u) - (y j + v)) ∂shellMeasure a) ∂shellMeasure a =
            ∫ p : R3 × R3, coulombG (((y i - y j) + p.1) - p.2) ∂((shellMeasure a).prod (shellMeasure a)) := fun j => by
        have hrew2 : ∀ u v : R3, coulombG ((y i + u) - (y j + v)) = coulombG (((y i - y j) + u) - v) :=
          fun u v => by congr 1; abel
        simp_rw [hrew2]
        exact (integral_prod _ (shell_shell_coulombG ha (y i - y j)).1).symm
      simp_rw [hpair_ij]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      refine add_le_add (shell_shell_coulombG ha (y i - y i)).2.1 ?_
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : y i - y j ≠ 0 := sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hj) (hy heq).symm
      exact (shell_shell_coulombG ha (y i - y j)).2.2 hne
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ u : R3, (∫ z : R3, coulombG ((y i + u) - z) ∂shellSmeared y a) ∂shellMeasure a
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (N : ℝ)⁻¹ * (a⁻¹ + ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_i i) (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) + ((N : ℝ) * a)⁻¹ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN_ne, ha.ne']
          ring
  -- Step 3: Combine into contEnergy ≤ energyN + 1/(2 N a) + a²/(2 R³)
  have hord : ∑ p ∈ orderedPairs N, coulombG (y p.1 - y p.2) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j) := by
    simpa [one_div] using sum_orderedPairs_eq_half (fun i j => coulombG (y i - y j)) (fun i j => coulombG_sub_comm (y i) (y j))
  unfold contEnergy energyN
  rw [hM2, hord]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (1 / 2 : ℝ) * (((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) + ((N : ℝ) * a)⁻¹) +
      (2 * R ^ 3)⁻¹ * ((N : ℝ)⁻¹ * (∑ i : Fin N, ‖y i‖ ^ 2) + a ^ 2) =
      ((N : ℝ) ^ 2)⁻¹ * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombG (y i - y j)) +
      (2 * (N : ℝ) * R ^ 3)⁻¹ * (∑ i : Fin N, ‖y i‖ ^ 2) + (2 * (N : ℝ) * a)⁻¹ + a ^ 2 / (2 * R ^ 3) := by
    field_simp [hN_ne, ha.ne', hR.ne']
    ring
  linarith

/-- Coupling each label to its shell of radius `a` costs at most `a`:
`W_1(ν_N, ν_N * σ_a) ≤ a`. -/
lemma wasserstein1_empiricalMeasure_shellSmeared_le {N : ℕ} (hN : 0 < N) (y : Fin N → R3)
    {a : ℝ} (ha : 0 < a) :
    wasserstein1 (empiricalMeasure y) (shellSmeared y a) ≤ a := by
  have := empiricalMeasure_isProbabilityMeasure hN y
  have := shellSmeared_isProbabilityMeasure hN y a
  have := shellMeasure_isProbabilityMeasure a
  refine wasserstein1_le_of_centered (0 : R3) fun φ hlip _ _ hφs => ?_
  rw [integral_empiricalMeasure hN y φ, integral_shellSmeared hN y a ((integrable_shellSmeared_iff hN y a).mp hφs)]
  have hdiff : (N : ℝ)⁻¹ * ∑ i : Fin N, φ (y i) -
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ u : R3, φ (y i + u) ∂shellMeasure a =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ u : R3, (φ (y i) - φ (y i + u)) ∂shellMeasure a := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_i : Integrable (fun u : R3 => φ (y i + u)) (shellMeasure a) :=
      (integrable_map_measure hlip.continuous.aestronglyMeasurable
        (measurable_const_add (y i)).aemeasurable).mp
        ((integrable_shellSmeared_iff hN y a).mp hφs i)
    rw [integral_sub (integrable_const _) hint_i, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul]
  rw [hdiff]
  have hterm : ∀ i : Fin N, ∫ u : R3, (φ (y i) - φ (y i + u)) ∂shellMeasure a ≤ a := fun i => by
    have hint_i : Integrable (fun u : R3 => φ (y i + u)) (shellMeasure a) :=
      (integrable_map_measure hlip.continuous.aestronglyMeasurable
        (measurable_const_add (y i)).aemeasurable).mp
        ((integrable_shellSmeared_iff hN y a).mp hφs i)
    calc ∫ u : R3, (φ (y i) - φ (y i + u)) ∂shellMeasure a
        ≤ ∫ _u : R3, a ∂shellMeasure a := by
          refine integral_mono_ae ((integrable_const _).sub hint_i) (integrable_const a) ?_
          filter_upwards [shellMeasure_ae_norm_eq ha] with u hu
          have h1 := hlip.dist_le_mul (y i) (y i + u)
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
          have hsub : y i - (y i + u) = -u := by abel
          rw [hsub, norm_neg, hu] at h1
          exact le_trans (le_abs_self _) h1
      _ = a := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ u : R3, (φ (y i) - φ (y i + u)) ∂shellMeasure a
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
    _ = a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- **Lemma 2.2 (Upper bound, Eq. 2.7)**: For every global minimizer `y : Fin N → R3` (`N ≥ 2`),
`W_1(ν_N, φ_R) ≤ (1 + 14 √2) * R * h`. -/
theorem static_transport_upper {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 2 ≤ N)
    {y : Fin N → R3} (hmin : IsGlobalMinimizer R y) :
    wasserstein1 (empiricalMeasure y) (ballMeasure R) ≤
      (1 + 14 * Real.sqrt 2) * R * hScale N := by
  have hNpos : 0 < N := by omega
  have hh_pos : 0 < hScale N := hScale_pos hNpos
  set a : ℝ := R * hScale N
  have ha : 0 < a := mul_pos hR hh_pos
  set μ : Measure R3 := shellSmeared y a
  have := empiricalMeasure_isProbabilityMeasure hNpos y
  have := shellSmeared_isProbabilityMeasure hNpos y a
  have := ballMeasure_isProbabilityMeasure hR
  have := shellMeasure_isProbabilityMeasure a
  have hμ_fin : HasFiniteCoulombEnergy μ := shellSmeared_hasFiniteCoulombEnergy hNpos y ha
  have hφ_fin : HasFiniteCoulombEnergy (ballMeasure R) := ballMeasure_hasFiniteCoulombEnergy hR
  -- Finite first and second moments for μ
  have hμ_M2 : Integrable (fun x : R3 => ‖x‖ ^ 2) μ := by
    refine (integrable_shellSmeared_iff hNpos y a).mpr fun i => ?_
    have hmeas_sq : AEStronglyMeasurable (fun x : R3 => ‖x‖ ^ 2)
        (Measure.map (fun u : R3 => y i + u) (shellMeasure a)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [integrable_map_measure hmeas_sq (measurable_const_add (y i)).aemeasurable]
    refine Integrable.mono' (integrable_const ((‖y i‖ + a) ^ 2))
      ((continuous_const.add continuous_id).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [shellMeasure_ae_norm_eq ha] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (by linarith [norm_add_le (y i) u, hu])
  have hμ_M1 : Integrable (fun x : R3 => dist x 0) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hμ_M2)
      (continuous_id.dist continuous_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, dist_zero_right, abs_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  -- Step 1: Energy bound E(μ) ≤ 9/(10 R) + h²/R
  have hE_le : contEnergy R μ ≤ 9 / (10 * R) + (hScale N) ^ 2 / R := by
    have h1 := contEnergy_shellSmeared_le hR hNpos hmin.injective ha
    have h2 := hmin.energyN_le hR hN
    have hh3 : (hScale N) ^ 3 = (N : ℝ)⁻¹ := hScale_cube hNpos
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hterm1 : (2 * (N : ℝ) * a)⁻¹ = (hScale N) ^ 2 / (2 * R) := by
      dsimp only [a]
      have hNinv : ((N : ℝ)⁻¹) = (hScale N) ^ 3 := hh3.symm
      calc (2 * (N : ℝ) * (R * hScale N))⁻¹
          = (N : ℝ)⁻¹ * (2 * R * hScale N)⁻¹ := by field_simp [hN_ne, hR.ne', hh_pos.ne']
        _ = (hScale N) ^ 3 * (2 * R * hScale N)⁻¹ := by rw [hNinv]
        _ = (hScale N) ^ 2 / (2 * R) := by field_simp [hR.ne', hh_pos.ne']
    have hterm2 : a ^ 2 / (2 * R ^ 3) = (hScale N) ^ 2 / (2 * R) := by
      dsimp only [a]; field_simp [hR.ne']
    have hnonneg : 0 ≤ 3 / (5 * (N : ℝ) * R) := by positivity
    have hhalf : (hScale N) ^ 2 / (2 * R) + (hScale N) ^ 2 / (2 * R) = (hScale N) ^ 2 / R := by ring
    dsimp only [μ]
    linarith
  -- Step 2: Equilibrium splitting Eq. (2.6) gives D(μ, φ_R) ≤ 2 h²/R and ∫ (‖x‖ - R)_+² dμ ≤ 2 R² h²
  have hsplit := equilibrium_splitting hR hμ_fin hμ_M2
  have hD_nn : 0 ≤ coulombDiscrepancy μ (ballMeasure R) := coulombDiscrepancy_nonneg hμ_fin hφ_fin
  have hzeta_nn : 0 ≤ ∫ x : R3, zetaR R x ∂μ := integral_nonneg fun x => zetaR_nonneg hR x
  have hD_le : coulombDiscrepancy μ (ballMeasure R) ≤ 2 * (hScale N) ^ 2 / R := by
    have h2eq : 2 * ((hScale N) ^ 2 / R) = 2 * (hScale N) ^ 2 / R := by ring
    linarith
  have hzeta_le : ∫ x : R3, zetaR R x ∂μ ≤ (hScale N) ^ 2 / R := by linarith
  have hexcess_int : Integrable (fun x : R3 => (max 0 (‖x‖ - R)) ^ 2) μ := by
    have hcont : Continuous (fun x : R3 => (max (0 : ℝ) (‖x‖ - R)) ^ 2) :=
      (continuous_const.max (continuous_norm.sub continuous_const)).pow 2
    refine Integrable.mono' hμ_M2 hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : max (0 : ℝ) (‖x‖ - R) ≤ ‖x‖ := max_le (norm_nonneg _) (by linarith)
    exact (sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr hle
  have hexcess_le : ∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ ≤ 2 * R ^ 2 * (hScale N) ^ 2 := by
    have h1 : ∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 / (2 * R ^ 3) ∂μ ≤ ∫ x : R3, zetaR R x ∂μ :=
      integral_mono (hexcess_int.div_const _) (integrable_zetaR hR hμ_M2) fun x => by
        rw [max_comm]; exact zetaR_ge hR x
    rw [integral_div] at h1
    have h2 : (∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ) / (2 * R ^ 3) ≤ (hScale N) ^ 2 / R := le_trans h1 hzeta_le
    rw [div_le_div_iff₀ (by positivity) hR] at h2
    have h3 : (∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ) * R ≤ (2 * R ^ 2 * (hScale N) ^ 2) * R := by linarith
    exact le_of_mul_le_mul_right h3 hR
  -- Step 3: W_1(μ, φ_R) ≤ 14 √2 R h via radial cutoff χ(x) = max 0 (min 1 (3 - ‖x‖ / R))
  have hW_μ_ball : wasserstein1 μ (ballMeasure R) ≤ 14 * Real.sqrt 2 * R * hScale N := by
    refine wasserstein1_le_of_centered (0 : R3) fun φ hlip hφ0 hφμ hφb => ?_
    let χ : R3 → ℝ := fun x => max 0 (min 1 (3 - ‖x‖ / R))
    have hχ_nn : ∀ x : R3, 0 ≤ χ x := fun x => le_max_left _ _
    have hχ_le1 : ∀ x : R3, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
    have hχ_one : ∀ x : R3, ‖x‖ ≤ 2 * R → χ x = 1 := fun x hx => by
      dsimp only [χ]
      have hge1 : 1 ≤ 3 - ‖x‖ / R := by
        have hle2 : ‖x‖ / R ≤ 2 := (div_le_iff₀ hR).mpr hx
        linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have hχ_zero : ∀ x : R3, 3 * R ≤ ‖x‖ → χ x = 0 := fun x hx => by
      dsimp only [χ]
      have hle0 : 3 - ‖x‖ / R ≤ 0 := by
        have hge3 : 3 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr (by linarith)
        linarith
      rw [min_eq_right (le_trans hle0 zero_le_one), max_eq_left hle0]
    have hχ_lip : ∀ x z : R3, |χ x - χ z| ≤ R⁻¹ * ‖x - z‖ := fun x z => by
      dsimp only [χ]
      have h1 : |max 0 (min 1 (3 - ‖x‖ / R)) - max 0 (min 1 (3 - ‖z‖ / R))| ≤
          |min 1 (3 - ‖x‖ / R) - min 1 (3 - ‖z‖ / R)| := by
        rw [max_comm 0 (min 1 (3 - ‖x‖ / R)), max_comm 0 (min 1 (3 - ‖z‖ / R))]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |min 1 (3 - ‖x‖ / R) - min 1 (3 - ‖z‖ / R)| ≤ |(3 - ‖x‖ / R) - (3 - ‖z‖ / R)| := by
        rcases min_cases (1 : ℝ) (3 - ‖x‖ / R) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases min_cases (1 : ℝ) (3 - ‖z‖ / R) with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;>
        rw [hx1, hz1, abs_le] <;>
        constructor <;>
        linarith [le_abs_self ((3 - ‖x‖ / R) - (3 - ‖z‖ / R)), neg_abs_le ((3 - ‖x‖ / R) - (3 - ‖z‖ / R))]
      have h3 : |(3 - ‖x‖ / R) - (3 - ‖z‖ / R)| = R⁻¹ * |‖z‖ - ‖x‖| := by
        have halg : (3 - ‖x‖ / R) - (3 - ‖z‖ / R) = R⁻¹ * (‖z‖ - ‖x‖) := by field_simp [hR.ne']; ring
        rw [halg, abs_mul, abs_of_pos (inv_pos.mpr hR)]
      have h4 : |‖z‖ - ‖x‖| ≤ ‖x - z‖ := by
        rw [norm_sub_rev]; exact abs_norm_sub_norm_le z x
      calc |max 0 (min 1 (3 - ‖x‖ / R)) - max 0 (min 1 (3 - ‖z‖ / R))|
          ≤ R⁻¹ * |‖z‖ - ‖x‖| := by linarith
        _ ≤ R⁻¹ * ‖x - z‖ := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hR.le)
    have hφ_bd : ∀ x : R3, |φ x| ≤ ‖x‖ := fun x => by
      have h1 := hlip.dist_le_mul x 0
      simpa [hφ0, Real.dist_eq, dist_zero_right] using h1
    -- χ * φ is 4-Lipschitz and vanishes for ‖x‖ > 3 R
    have hlip4 : LipschitzWith 4 (fun x : R3 => χ x * φ x) := by
      refine LipschitzWith.of_dist_le_mul fun x z => ?_
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
      by_cases hxz : 3 * R ≤ ‖x‖ ∧ 3 * R ≤ ‖z‖
      · rw [hχ_zero x hxz.1, hχ_zero z hxz.2, zero_mul, zero_mul, sub_self, abs_zero]
        positivity
      · have hone_le : ∀ u v : R3, ‖u‖ ≤ 3 * R → |χ u * φ u - χ v * φ v| ≤ 4 * ‖u - v‖ := fun u v hu => by
          have hsplit_uv : χ u * φ u - χ v * φ v = (χ u - χ v) * φ u + χ v * (φ u - φ v) := by ring
          rw [hsplit_uv]
          have ht1 : |(χ u - χ v) * φ u| ≤ 3 * ‖u - v‖ := by
            rw [abs_mul]
            calc |χ u - χ v| * |φ u|
                ≤ (R⁻¹ * ‖u - v‖) * (3 * R) :=
                  mul_le_mul (hχ_lip u v) (le_trans (hφ_bd u) hu) (abs_nonneg _) (by positivity)
              _ = 3 * ‖u - v‖ := by field_simp [hR.ne']
          have ht2 : |χ v * (φ u - φ v)| ≤ ‖u - v‖ := by
            rw [abs_mul, abs_of_nonneg (hχ_nn v)]
            have hφuv : |φ u - φ v| ≤ ‖u - v‖ := by
              simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul u v
            calc χ v * |φ u - φ v| ≤ 1 * ‖u - v‖ := mul_le_mul (hχ_le1 v) hφuv (abs_nonneg _) zero_le_one
              _ = ‖u - v‖ := one_mul _
          linarith [abs_add_le ((χ u - χ v) * φ u) (χ v * (φ u - φ v))]
        by_cases hx : ‖x‖ ≤ 3 * R
        · exact hone_le x z hx
        · push Not at hx
          have hz : ‖z‖ ≤ 3 * R := by
            by_contra hnot; push Not at hnot; exact hxz ⟨hx.le, hnot.le⟩
          rw [abs_sub_comm, norm_sub_rev]
          exact hone_le z x hz
    have hsupp : ∀ x : R3, 3 * R < ‖x‖ → χ x * φ x = 0 := fun x hx => by
      rw [hχ_zero x hx.le, zero_mul]
    -- Part A: Main term via Coulomb Ḣ⁻¹ duality (Direction 1, Lipschitz test)
    have hmain : |∫ x : R3, χ x * φ x ∂μ - ∫ x : R3, χ x * φ x ∂ballMeasure R| ≤
        12 * Real.sqrt 2 * R * hScale N := by
      have hdual := abs_integral_sub_le_coulombDiscrepancy_lipschitz hμ_fin hφ_fin hlip4 (by positivity : 0 < 3 * R) hsupp
      have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
      rw [h4, ← Real.sqrt_mul (div_nonneg hD_nn (by positivity))] at hdual
      have hrad : coulombDiscrepancy μ (ballMeasure R) / (4 * Real.pi) * (4 ^ 2 * (4 / 3 * Real.pi * (3 * R) ^ 3)) ≤
          (12 * Real.sqrt 2 * R * hScale N) ^ 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have halg1 : coulombDiscrepancy μ (ballMeasure R) / (4 * Real.pi) * (4 ^ 2 * (4 / 3 * Real.pi * (3 * R) ^ 3)) =
            144 * R ^ 3 * coulombDiscrepancy μ (ballMeasure R) := by
          field_simp [hpi]; ring
        have halg2 : 144 * R ^ 3 * (2 * (hScale N) ^ 2 / R) = (12 * Real.sqrt 2 * R * hScale N) ^ 2 := by
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          field_simp [hR.ne']
          nlinarith [hsq2, sq_nonneg (R * hScale N)]
        rw [halg1, ← halg2]
        exact mul_le_mul_of_nonneg_left hD_le (by positivity)
      calc |∫ x : R3, χ x * φ x ∂μ - ∫ x : R3, χ x * φ x ∂ballMeasure R|
          ≤ Real.sqrt (coulombDiscrepancy μ (ballMeasure R) / (4 * Real.pi) * (4 ^ 2 * (4 / 3 * Real.pi * (3 * R) ^ 3))) := hdual
        _ ≤ Real.sqrt ((12 * Real.sqrt 2 * R * hScale N) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 12 * Real.sqrt 2 * R * hScale N := Real.sqrt_sq (by positivity)
    -- Part B: Tail term ∫ (1 - χ) φ d(μ - φ_R) ≤ 2 √2 R h
    have htail_ball : ∫ x : R3, (1 - χ x) * φ x ∂ballMeasure R = 0 := by
      have hae : ∀ᵐ x : R3 ∂ballMeasure R, ‖x‖ < R := by
        unfold ballMeasure ballDensity
        have hd : Measurable (fun x : R3 => ENNReal.ofReal
            (if ‖x‖ < R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0)) :=
          ENNReal.measurable_ofReal.comp
            (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
              measurable_const measurable_const)
        rw [ae_withDensity_iff hd]
        refine Filter.Eventually.of_forall fun x hx => ?_
        by_contra hnot; simp [hnot] at hx
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      rw [hχ_one x (by linarith), sub_self, zero_mul]
      rfl
    have hχ_cont : Continuous χ :=
      continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const R)))
    have htail_μ_int : Integrable (fun x : R3 => (1 - χ x) * φ x) μ := by
      refine Integrable.mono' hφμ.abs ((continuous_const.sub hχ_cont).mul hlip.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le1 x))]
      simpa using mul_le_mul_of_nonneg_right (show 1 - χ x ≤ 1 by linarith [hχ_nn x]) (abs_nonneg (φ x))
    have htail_μ : |∫ x : R3, (1 - χ x) * φ x ∂μ| ≤ 2 * Real.sqrt 2 * R * hScale N := by
      have hpt : ∀ x : R3, ‖(1 - χ x) * φ x‖ ≤ 2 * max 0 (‖x‖ - R) := fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le1 x))]
        by_cases hx : ‖x‖ ≤ 2 * R
        · rw [hχ_one x hx, sub_self, zero_mul]; exact mul_nonneg (by norm_num) (le_max_left _ _)
        · push Not at hx
          have h1 : 1 - χ x ≤ 1 := by linarith [hχ_nn x]
          have h2 : ‖x‖ ≤ 2 * (‖x‖ - R) := by linarith
          have h3 : ‖x‖ - R = max 0 (‖x‖ - R) := (max_eq_right (by linarith)).symm
          calc (1 - χ x) * |φ x| ≤ 1 * ‖x‖ := mul_le_mul h1 (hφ_bd x) (abs_nonneg _) zero_le_one
            _ = ‖x‖ := one_mul _
            _ ≤ 2 * max 0 (‖x‖ - R) := by linarith
      have hex_int1 : Integrable (fun x : R3 => max 0 (‖x‖ - R)) μ := by
        have hcont : Continuous (fun x : R3 => max (0 : ℝ) (‖x‖ - R)) :=
          continuous_const.max (continuous_norm.sub continuous_const)
        refine Integrable.mono' hμ_M1 hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), dist_zero_right]
        exact max_le (norm_nonneg _) (by linarith)
      -- Cauchy-Schwarz on probability measure μ: (∫ g dμ)² ≤ ∫ g² dμ
      have hCS : (∫ x : R3, max 0 (‖x‖ - R) ∂μ) ≤ Real.sqrt (∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ) := by
        set m := ∫ x : R3, max 0 (‖x‖ - R) ∂μ
        have hvar_nn : 0 ≤ ∫ x : R3, (max 0 (‖x‖ - R) - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun x : R3 => (max 0 (‖x‖ - R) - m) ^ 2) =
            fun x => ((max 0 (‖x‖ - R)) ^ 2 - (2 * m) * max 0 (‖x‖ - R)) + m ^ 2 := funext fun _ => by ring
        have h01 : Integrable (fun x : R3 => (max 0 (‖x‖ - R)) ^ 2 - (2 * m) * max 0 (‖x‖ - R)) μ :=
          hexcess_int.sub (hex_int1.const_mul (2 * m))
        rw [hexp, integral_add h01 (integrable_const _), integral_sub hexcess_int (hex_int1.const_mul (2 * m)),
          integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hvar_nn
        have hmsq : m ^ 2 ≤ ∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ := by linarith
        have hm_nn : 0 ≤ m := integral_nonneg fun _ => le_max_left _ _
        calc m ≤ Real.sqrt (m ^ 2) := by rw [Real.sqrt_sq hm_nn]
          _ ≤ Real.sqrt (∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ) := Real.sqrt_le_sqrt hmsq
      calc |∫ x : R3, (1 - χ x) * φ x ∂μ|
          ≤ ∫ x : R3, ‖(1 - χ x) * φ x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : R3, 2 * max 0 (‖x‖ - R) ∂μ := integral_mono htail_μ_int.norm (hex_int1.const_mul 2) hpt
        _ = 2 * ∫ x : R3, max 0 (‖x‖ - R) ∂μ := integral_const_mul _ _
        _ ≤ 2 * Real.sqrt (∫ x : R3, (max 0 (‖x‖ - R)) ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hCS (by norm_num)
        _ ≤ 2 * Real.sqrt (2 * R ^ 2 * (hScale N) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexcess_le) (by norm_num)
        _ = 2 * Real.sqrt 2 * R * hScale N := by
            have heq : 2 * R ^ 2 * (hScale N) ^ 2 = (Real.sqrt 2 * R * hScale N) ^ 2 := by
              ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            rw [heq, Real.sqrt_sq (by positivity)]; ring
    -- Combine main + tail
    have hsplit_int : ∀ (ρ : Measure R3) [IsProbabilityMeasure ρ],
        Integrable φ ρ → Integrable (fun x : R3 => χ x * φ x) ρ → Integrable (fun x : R3 => (1 - χ x) * φ x) ρ →
        ∫ x : R3, φ x ∂ρ = (∫ x : R3, χ x * φ x ∂ρ) + ∫ x : R3, (1 - χ x) * φ x ∂ρ := fun ρ _ _ h1 h2 => by
      rw [← integral_add h1 h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hχφ_μ : Integrable (fun x : R3 => χ x * φ x) μ := by
      refine Integrable.mono' hφμ.abs (hχ_cont.mul hlip.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn x)]
      simpa using mul_le_mul_of_nonneg_right (hχ_le1 x) (abs_nonneg (φ x))
    have hχφ_b : Integrable (fun x : R3 => χ x * φ x) (ballMeasure R) := by
      refine Integrable.mono' hφb.abs (hχ_cont.mul hlip.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn x)]
      simpa using mul_le_mul_of_nonneg_right (hχ_le1 x) (abs_nonneg (φ x))
    have htail_b_int : Integrable (fun x : R3 => (1 - χ x) * φ x) (ballMeasure R) := by
      refine Integrable.mono' hφb.abs ((continuous_const.sub hχ_cont).mul hlip.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le1 x))]
      simpa using mul_le_mul_of_nonneg_right (show 1 - χ x ≤ 1 by linarith [hχ_nn x]) (abs_nonneg (φ x))
    rw [hsplit_int μ hφμ hχφ_μ htail_μ_int, hsplit_int (ballMeasure R) hφb hχφ_b htail_b_int, htail_ball, add_zero]
    linarith [le_abs_self ((∫ x : R3, χ x * φ x ∂μ) - ∫ x : R3, χ x * φ x ∂ballMeasure R),
      le_abs_self (∫ x : R3, (1 - χ x) * φ x ∂μ)]
  -- Step 4: Triangle inequality W_1(ν_N, φ_R) ≤ W_1(ν_N, μ) + W_1(μ, φ_R) ≤ (1 + 14 √2) R h
  have htri := wasserstein1_triangle (0 : R3) (integrable_empiricalMeasure hNpos y _) hμ_M1
    (integrable_ballMeasure_dist_zero hR)
  have hcouple := wasserstein1_empiricalMeasure_shellSmeared_le hNpos y ha
  have hcomb : a + 14 * Real.sqrt 2 * R * hScale N = (1 + 14 * Real.sqrt 2) * R * hScale N := by
    dsimp only [a]; ring
  linarith

end ColdMeanField

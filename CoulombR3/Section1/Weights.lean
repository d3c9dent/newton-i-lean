import Mathlib
import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus
import CoulombR3.Section1.Virial
import CoulombR3.Section1.Occupation

/-!
# Section 1.2.1: Test Groups and the Weighted Impulse Estimate (Lemma 1.2)

Formalization of Section 1.2.1 (`l:weight`, eqs. `eq:smallgroup`, `eq:bweight`, `eq:gm`,
`eq:distfn`, `eq:orderedimpulse`, `eq:impulse`) of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*.

Main results:
- `ordered_impulse_pow` and `ordered_impulse_sq`: the general ordered-impulse inequalities `(OI)`,
  exported for reuse in Section 1.3 (`s:probe`).
- `TestGroup.apriori_bounds`: uniform a priori bounds \eqref{eq:gm}.
- `TestGroup.shell_dist_bound`: dyadic shell distribution bound \eqref{eq:distfn}.
- `lemma_1_2`: complete statement of Lemma 1.2 (`l:weight`), combining \eqref{eq:gm} and
  \eqref{eq:impulse}.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### General Ordered-Impulse Inequality (OI) -/

/-- First ordered-impulse inequality `(OI)`:
If `r > 0` on a measurable set `B` and `volume (B ∩ {r ≤ p}) ≤ C₀ * p / Q` for all `p > 0`,
then for any `d > 0` and integer `ν ≥ 2`,
`∫⁻ t in B ∩ {r ≥ d}, ENNReal.ofReal (r t ^ ν)⁻¹ ≤ ENNReal.ofReal ((2 / (1 - 2^(1 - ν))) * C₀ * d^(1 - ν) / Q)`. -/
lemma ordered_impulse_lintegral_pow {B : Set ℝ} (hB : MeasurableSet B)
    {r : ℝ → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ t ∈ B, 0 < r t)
    {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 < Q)
    (hdist : ∀ p : ℝ, 0 < p → volume (B ∩ {t | r t ≤ p}) ≤ ENNReal.ofReal (C₀ * p / Q))
    {d : ℝ} (hd : 0 < d) {ν : ℕ} (hν : 2 ≤ ν) :
    ∫⁻ t in B ∩ {t | d ≤ r t}, ENNReal.ofReal ((r t ^ ν)⁻¹) ≤
      ENNReal.ofReal (4 * C₀ * (d ^ (ν - 1))⁻¹ / Q) := by
  let shell (m : ℕ) : Set ℝ := B ∩ {t | (2 : ℝ) ^ m * d ≤ r t ∧ r t < (2 : ℝ) ^ (m + 1) * d}
  have hshell_meas : ∀ m, MeasurableSet (shell m) := fun m =>
    hB.inter ((measurableSet_le measurable_const hr_meas).inter
      (measurableSet_lt hr_meas measurable_const))
  have hcover : B ∩ {t | d ≤ r t} ⊆ ⋃ m : ℕ, shell m := by
    intro t ⟨htB, hdt⟩
    have hq_ge1 : 1 ≤ r t / d := (one_le_div hd).mpr hdt
    let m : ℕ := Nat.floor (Real.logb 2 (r t / d))
    have hlog_nn : 0 ≤ Real.logb 2 (r t / d) := Real.logb_nonneg (by norm_num) hq_ge1
    have hm_le : (m : ℝ) ≤ Real.logb 2 (r t / d) := Nat.floor_le hlog_nn
    have hm_lt : Real.logb 2 (r t / d) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_le : (2 : ℝ) ^ m ≤ r t / d := by
      have h1 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (r t / d)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
      rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hr_pos t htB) hd)] at h1
      exact h1
    have h2_lt : r t / d < (2 : ℝ) ^ (m + 1) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (r t / d)) < (2 : ℝ) ^ ((m : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm_lt
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hr_pos t htB) hd),
        show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
      exact h1
    refine mem_iUnion.mpr ⟨m, htB, ?_, ?_⟩
    · exact (le_div_iff₀ hd).mp h2_le
    · exact (div_lt_iff₀ hd).mp h2_lt
  have hshell_bound : ∀ m : ℕ,
      ∫⁻ t in shell m, ENNReal.ofReal ((r t ^ ν)⁻¹) ≤
        ENNReal.ofReal ((2 * C₀ * (d ^ (ν - 1))⁻¹ / Q) * ((2 : ℝ)⁻¹) ^ m) := by
    intro m
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m * d := by positivity
    have hpt : ∀ t ∈ shell m, ENNReal.ofReal ((r t ^ ν)⁻¹) ≤ ENNReal.ofReal ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) := by
      intro t ht
      refine ENNReal.ofReal_le_ofReal ?_
      exact inv_anti₀ (pow_pos h2m_pos ν) (pow_le_pow_left₀ h2m_pos.le ht.2.1 ν)
    have h1 : ∫⁻ t in shell m, ENNReal.ofReal ((r t ^ ν)⁻¹) ≤
        ENNReal.ofReal ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) * volume (shell m) := by
      calc ∫⁻ t in shell m, ENNReal.ofReal ((r t ^ ν)⁻¹)
          ≤ ∫⁻ _t in shell m, ENNReal.ofReal ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) :=
            setLIntegral_mono' (hshell_meas m) hpt
        _ = ENNReal.ofReal ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) * volume (shell m) := by
            rw [setLIntegral_const]
    have hvol : volume (shell m) ≤ ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (m + 1) * d) / Q) := by
      refine (measure_mono ?_).trans (hdist ((2 : ℝ) ^ (m + 1) * d) (by positivity))
      intro t ht
      exact ⟨ht.1, ht.2.2.le⟩
    have hprod :
        ENNReal.ofReal ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) * ENNReal.ofReal (C₀ * ((2 : ℝ) ^ (m + 1) * d) / Q) ≤
        ENNReal.ofReal ((2 * C₀ * (d ^ (ν - 1))⁻¹ / Q) * ((2 : ℝ)⁻¹) ^ m) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_d : d ^ ν = d ^ (ν - 1) * d := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ν), pow_succ]
      have hpow_2 : ((2 : ℝ) ^ m) ^ ν = ((2 : ℝ) ^ (ν - 1)) ^ m * (2 : ℝ) ^ m := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        have : (ν - 1) * m + m = ν * m := by
          have : (ν - 1) + 1 = ν := Nat.sub_add_cancel (by omega)
          calc (ν - 1) * m + m = ((ν - 1) + 1) * m := by ring
            _ = ν * m := by rw [this]
        linarith
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (ν - 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (ν - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have h2m_inv : (((2 : ℝ) ^ (ν - 1)) ^ m)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ m := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2ge2) m
      have hcalc :
          ((((2 : ℝ) ^ m * d) ^ ν)⁻¹) * (C₀ * ((2 : ℝ) ^ (m + 1) * d) / Q) =
          (2 * C₀ * (d ^ (ν - 1))⁻¹ / Q) * (((2 : ℝ) ^ (ν - 1)) ^ m)⁻¹ := by
        rw [mul_pow, hpow_d, hpow_2, pow_succ]
        have h1' : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2' : ((2 : ℝ) ^ (ν - 1)) ^ m ≠ 0 := by positivity
        have h3' : d ≠ 0 := ne_of_gt hd
        have h4' : d ^ (ν - 1) ≠ 0 := by positivity
        have h5' : Q ≠ 0 := ne_of_gt hQ
        field_simp [h1', h2', h3', h4', h5']
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left h2m_inv (by positivity)
    exact h1.trans ((by gcongr : _ * volume (shell m) ≤ _ * ENNReal.ofReal _).trans hprod)
  calc ∫⁻ t in B ∩ {t | d ≤ r t}, ENNReal.ofReal ((r t ^ ν)⁻¹)
      ≤ ∫⁻ t in ⋃ m : ℕ, shell m, ENNReal.ofReal ((r t ^ ν)⁻¹) :=
        lintegral_mono_set hcover
    _ ≤ ∑' m : ℕ, ∫⁻ t in shell m, ENNReal.ofReal ((r t ^ ν)⁻¹) :=
        lintegral_iUnion_le shell _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 * C₀ * (d ^ (ν - 1))⁻¹ / Q) * ((2 : ℝ)⁻¹) ^ m) :=
        tsum_le_tsum hshell_bound
    _ = ENNReal.ofReal (∑' m : ℕ, (2 * C₀ * (d ^ (ν - 1))⁻¹ / Q) * ((2 : ℝ)⁻¹) ^ m) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)]
        simp_rw [← one_div]
        exact summable_geometric_two.mul_left _
    _ = ENNReal.ofReal (4 * C₀ * (d ^ (ν - 1))⁻¹ / Q) := by
        simp_rw [← one_div]
        rw [tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- Second ordered-impulse inequality `(OI)`:
`(∫⁻ t in B, ofReal (r t ^ 2)⁻¹)² ≤ ofReal (8 * C₀ / Q) * ∫⁻ t in B, ofReal (r t ^ 3)⁻¹`. -/
lemma ordered_impulse_lintegral_sq {B : Set ℝ} (hB : MeasurableSet B)
    {r : ℝ → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ t ∈ B, 0 < r t)
    {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 < Q)
    (hdist : ∀ p : ℝ, 0 < p → volume (B ∩ {t | r t ≤ p}) ≤ ENNReal.ofReal (C₀ * p / Q)) :
    (∫⁻ t in B, ENNReal.ofReal ((r t ^ 2)⁻¹)) ^ 2 ≤
      ENNReal.ofReal (8 * C₀ / Q) * ∫⁻ t in B, ENNReal.ofReal ((r t ^ 3)⁻¹) := by
  let μ : Measure ℝ := volume.restrict B
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((r t ^ 2)⁻¹)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp ((hr_meas.pow_const 2).inv)
  have hsq : (∫⁻ t, f t ∂μ) ^ 2 = ∫⁻ t, f t * (∫⁻ u, f u ∂μ) ∂μ := by
    rw [sq, lintegral_mul_const _ hf_meas]
  have hsym : ∫⁻ t, f t * (∫⁻ u, f u ∂μ) ∂μ ≤
      2 * ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ := by
    let T₁ : Set (ℝ × ℝ) := {p | r p.1 ≤ r p.2}
    let T₂ : Set (ℝ × ℝ) := {p | r p.2 ≤ r p.1}
    have hT₁_meas : MeasurableSet T₁ := measurableSet_le (hr_meas.comp measurable_fst) (hr_meas.comp measurable_snd)
    have hT₂_meas : MeasurableSet T₂ := measurableSet_le (hr_meas.comp measurable_snd) (hr_meas.comp measurable_fst)
    have hprod_eq : ∫⁻ t, f t * (∫⁻ u, f u ∂μ) ∂μ =
        ∫⁻ p : ℝ × ℝ, f p.1 * f p.2 ∂(μ.prod μ) := by
      rw [lintegral_prod (f := fun p : ℝ × ℝ => f p.1 * f p.2)
        ((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).aemeasurable]
      congr 1; funext t
      dsimp only
      rw [lintegral_const_mul _ hf_meas]
    have hsplit : ∀ p : ℝ × ℝ, f p.1 * f p.2 ≤
        T₁.indicator (fun p => f p.1 * f p.2) p + T₂.indicator (fun p => f p.1 * f p.2) p := by
      intro p
      rcases le_total (r p.1) (r p.2) with h | h
      · simp [T₁, h]
      · simp [T₂, h]
    have hT1_eval : ∫⁻ p, T₁.indicator (fun p => f p.1 * f p.2) p ∂(μ.prod μ) =
        ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ := by
      rw [lintegral_prod (f := T₁.indicator (fun p : ℝ × ℝ => f p.1 * f p.2))
        (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).indicator hT₁_meas).aemeasurable]
      congr 1; funext t
      have hind : ∀ u, T₁.indicator (fun p => f p.1 * f p.2) (t, u) =
          ({u | r t ≤ r u}).indicator (fun u => f t * f u) u := by
        intro u; by_cases h : r t ≤ r u <;> simp [T₁, h]
      simp_rw [hind]
      rw [lintegral_indicator (measurableSet_le measurable_const hr_meas), lintegral_const_mul _ hf_meas]
    have hT2_eval : ∫⁻ p, T₂.indicator (fun p => f p.1 * f p.2) p ∂(μ.prod μ) =
        ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ := by
      rw [lintegral_prod_symm (f := T₂.indicator (fun p : ℝ × ℝ => f p.1 * f p.2))
        (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).indicator hT₂_meas).aemeasurable]
      congr 1; funext t
      have hind : ∀ u, T₂.indicator (fun p => f p.1 * f p.2) (u, t) =
          ({u | r t ≤ r u}).indicator (fun u => f t * f u) u := by
        intro u; by_cases h : r t ≤ r u <;> simp [T₂, h, mul_comm]
      simp_rw [hind]
      rw [lintegral_indicator (measurableSet_le measurable_const hr_meas), lintegral_const_mul _ hf_meas]
    rw [hprod_eq]
    calc ∫⁻ p, f p.1 * f p.2 ∂(μ.prod μ)
        ≤ ∫⁻ p, (T₁.indicator (fun p => f p.1 * f p.2) p +
            T₂.indicator (fun p => f p.1 * f p.2) p) ∂(μ.prod μ) := lintegral_mono hsplit
      _ = (∫⁻ p, T₁.indicator (fun p => f p.1 * f p.2) p ∂(μ.prod μ)) +
          (∫⁻ p, T₂.indicator (fun p => f p.1 * f p.2) p ∂(μ.prod μ)) :=
          lintegral_add_left
            ((hf_meas.comp measurable_fst |>.mul (hf_meas.comp measurable_snd)).indicator hT₁_meas) _
      _ = 2 * ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ := by
          rw [hT1_eval, hT2_eval, two_mul]
  have hinner : ∀ t ∈ B,
      f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ≤
        ENNReal.ofReal (4 * C₀ / Q) * ENNReal.ofReal ((r t ^ 3)⁻¹) := by
    intro t ht
    have hrt : 0 < r t := hr_pos t ht
    have hrest : ∫⁻ u in {u | r t ≤ r u}, f u ∂μ =
        ∫⁻ u in B ∩ {u | r t ≤ r u}, f u := by
      simp only [μ, Measure.restrict_restrict (measurableSet_le measurable_const hr_meas), Set.inter_comm]
    rw [hrest]
    have hpow := ordered_impulse_lintegral_pow hB hr_meas hr_pos hC₀ hQ hdist hrt (ν := 2) le_rfl
    simp only [Nat.reduceSub, pow_one] at hpow
    calc f t * ∫⁻ u in B ∩ {u | r t ≤ r u}, f u
        ≤ ENNReal.ofReal ((r t ^ 2)⁻¹) * ENNReal.ofReal (4 * C₀ * (r t)⁻¹ / Q) := by
          gcongr
      _ = ENNReal.ofReal ((r t ^ 2)⁻¹ * (4 * C₀ * (r t)⁻¹ / Q)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((4 * C₀ / Q) * (r t ^ 3)⁻¹) := by
          congr 1; field_simp [ne_of_gt hrt, ne_of_gt hQ]
      _ = ENNReal.ofReal (4 * C₀ / Q) * ENNReal.ofReal ((r t ^ 3)⁻¹) :=
          ENNReal.ofReal_mul (by positivity)
  have hmain : ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ ≤
      ENNReal.ofReal (4 * C₀ / Q) * ∫⁻ t, ENNReal.ofReal ((r t ^ 3)⁻¹) ∂μ := by
    calc ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ
        ≤ ∫⁻ t, ENNReal.ofReal (4 * C₀ / Q) * ENNReal.ofReal ((r t ^ 3)⁻¹) ∂μ :=
          setLIntegral_mono' hB hinner
      _ = ENNReal.ofReal (4 * C₀ / Q) * ∫⁻ t, ENNReal.ofReal ((r t ^ 3)⁻¹) ∂μ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hr_meas.pow_const 3).inv))
  calc (∫⁻ t in B, ENNReal.ofReal ((r t ^ 2)⁻¹)) ^ 2
      = ∫⁻ t, f t * (∫⁻ u, f u ∂μ) ∂μ := hsq
    _ ≤ 2 * ∫⁻ t, f t * (∫⁻ u in {u | r t ≤ r u}, f u ∂μ) ∂μ := hsym
    _ ≤ 2 * (ENNReal.ofReal (4 * C₀ / Q) * ∫⁻ t, ENNReal.ofReal ((r t ^ 3)⁻¹) ∂μ) := by
        gcongr
    _ = ENNReal.ofReal (8 * C₀ / Q) * ∫⁻ t in B, ENNReal.ofReal ((r t ^ 3)⁻¹) := by
        rw [← mul_assoc]
        congr 1
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-! ### Test groups and pair quantities -/

/-- A test group of `k` particles on `[0, s]` (`0 ≤ s ≤ T ≤ 1`) with `N ≥ 3`, `B_i = 0`, bounded
Lipschitz background field `E`, and initial/perturbation bounds \eqref{eq:smallgroup}. -/
structure TestGroup (k : ℕ) extends GroupSystem k where
  ht₀ : t₀ = 0
  s_le_one : t₁ ≤ 1
  hN3 : 3 ≤ N
  G : ℝ
  hG : 0 ≤ G
  C₀ : ℝ
  hC₀ : 0 < C₀
  Emax : ℝ
  hEmax : 0 ≤ Emax
  hB_zero : ∀ i t, B i t = 0
  hF_bound : ∀ i, ∀ t ∈ Icc t₀ t₁, ‖F i t‖ ≤ Emax
  hg_bound : ∀ i, ∀ t ∈ Icc t₀ t₁, ‖g i t‖ ≤ G * N ^ (-(1 / 3 : ℝ))
  hinit_xv : ∀ i, ‖x i 0‖ + ‖v i 0‖ ≤ C₀
  hinit_sep : ∀ i j, cls i = cls j → i ≠ j → (C₀ * N)⁻¹ ≤ ‖x i 0 - x j 0‖

namespace TestGroup

variable {k : ℕ} (TG : TestGroup k)

/-- Relative velocity `v_{ij}(t) = v_i(t) - v_j(t)`. -/
noncomputable def vRel (i j : Fin k) (t : ℝ) : R3 :=
  TG.v i t - TG.v j t

/-- Combined phase-space distance scale `q_{ij}(t) = min(1, r_{ij} + |v_{ij}| + (N r_{ij})^{-1/2})`. -/
noncomputable def qScale (i j : Fin k) (t : ℝ) : ℝ :=
  min 1 (TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹)

/-- Singular integral `D_{ij}(J') = N⁻¹ ∫_{J'} r_{ij}^{-3} dt`. -/
noncomputable def D_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  TG.N⁻¹ * ∫ t in J', (TG.r i j t ^ 3)⁻¹

/-- Integrated pair impulse `I_{ij}(J') = N⁻¹ ∫_{J'} r_{ij}^{-2} dt`. -/
noncomputable def I_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  TG.N⁻¹ * ∫ t in J', (TG.r i j t ^ 2)⁻¹

/-- Weighted singular integral `W_{ij}(J') = N⁻¹ ∫_{J'} (1 + |log q|)² / (r³ q) dt` \eqref{eq:bweight}. -/
noncomputable def W_int (i j : Fin k) (J' : Set ℝ) : ℝ :=
  TG.N⁻¹ * ∫ t in J', (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)

lemma zero_mem_J : (0 : ℝ) ∈ TG.J := by
  change (0 : ℝ) ∈ Icc TG.t₀ TG.t₁
  rw [TG.ht₀]
  exact ⟨le_rfl, TG.ht₀ ▸ TG.ht⟩

lemma len_le_one : TG.t₁ - TG.t₀ ≤ 1 := by
  rw [TG.ht₀, sub_zero]; exact TG.s_le_one

lemma N_rpow_neg_third_le_one : TG.N ^ (-(1 / 3 : ℝ)) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ TG.N := by linarith [TG.hN3]
  have h2 : TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.N ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  simpa using h2

lemma qScale_le_one (i j : Fin k) (t : ℝ) : TG.qScale i j t ≤ 1 :=
  min_le_left _ _

lemma qScale_ge_N_neg_third {i j : Fin k} (hsim : TG.sim i j) {t : ℝ} (ht : t ∈ TG.J) :
    TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.qScale i j t := by
  unfold qScale
  refine le_min TG.N_rpow_neg_third_le_one ?_
  have hr_pos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
  have hN_pos : 0 < TG.N := TG.hN
  have hsum_nn : 0 ≤ TG.r i j t + (Real.sqrt (TG.N * TG.r i j t))⁻¹ := by positivity
  -- `(r + (Nr)^{-1/2})³ ≥ 3 r (Nr)⁻¹ = 3/N ≥ 1/N`.
  have hcube : (TG.N ^ (-(1 / 3 : ℝ))) ^ 3 ≤ (TG.r i j t + (Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 3 := by
    have hpow : (TG.N ^ (-(1 / 3 : ℝ))) ^ 3 = TG.N⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num [Real.rpow_neg_one]
    rw [hpow]
    have hsq : ((Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 2 = (TG.N * TG.r i j t)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (mul_pos hN_pos hr_pos).le]
    have hterm : 3 * TG.r i j t * ((Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 2 = 3 * TG.N⁻¹ := by
      rw [hsq]; field_simp [ne_of_gt hN_pos, ne_of_gt hr_pos]
    have hexp : (TG.r i j t + (Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 3 =
        TG.r i j t ^ 3 + 3 * TG.r i j t ^ 2 * (Real.sqrt (TG.N * TG.r i j t))⁻¹ +
        3 * TG.r i j t * ((Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 2 +
        ((Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 3 := by ring
    have h1 : 0 ≤ TG.r i j t ^ 3 := by positivity
    have h2 : 0 ≤ 3 * TG.r i j t ^ 2 * (Real.sqrt (TG.N * TG.r i j t))⁻¹ := by positivity
    have h3 : 0 ≤ ((Real.sqrt (TG.N * TG.r i j t))⁻¹) ^ 3 := by positivity
    have hNinv : 0 < TG.N⁻¹ := inv_pos.mpr hN_pos
    linarith
  have hle : TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.r i j t + (Real.sqrt (TG.N * TG.r i j t))⁻¹ := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hsum_nn (by norm_num : 3 ≠ 0)
    linarith
  linarith [norm_nonneg (TG.vRel i j t)]

lemma qScale_pos {i j : Fin k} (hsim : TG.sim i j) {t : ℝ} (ht : t ∈ TG.J) :
    0 < TG.qScale i j t :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos TG.hN _) (TG.qScale_ge_N_neg_third hsim ht)

lemma qScale_continuousOn {i j : Fin k} (hsim : TG.sim i j) :
    ContinuousOn (TG.qScale i j) TG.J := by
  unfold qScale vRel
  refine continuousOn_const.inf ?_
  have hr_cont : ContinuousOn (TG.r i j) TG.J := ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hv_cont : ContinuousOn (fun t => ‖TG.v i t - TG.v j t‖) TG.J :=
    ((TG.hv_cont i).sub (TG.hv_cont j)).norm
  have hsqrt_cont : ContinuousOn (fun t => (Real.sqrt (TG.N * TG.r i j t))⁻¹) TG.J := by
    refine ((continuousOn_const.mul hr_cont).sqrt).inv₀ fun t ht => ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos TG.hN (TG.hsep i j hsim.1 hsim.2 t ht)))
  exact (hr_cont.add hv_cont).add hsqrt_cont

/-! ### Step 1 of Lemma 1.2: Uniform a priori bounds (`eq:gm`) -/

/-- Explicit a priori constant for \eqref{eq:gm} depending only on `(k_*, G, C₀, Emax)`. -/
noncomputable def gmConst (k_star : ℕ) (G C₀ Emax : ℝ) : ℝ :=
  let ks : ℝ := (k_star : ℝ)
  let H0 : ℝ := 2 * ks * (C₀ + G) ^ 2 + ks ^ 2 * C₀
  let α : ℝ := 8 * ks * Emax + 8 * G * ks ^ 2
  let β : ℝ := 4 * H0 + 8 * G * ks ^ 2 * (2 * Emax + G ^ 4)
  let Y_b : ℝ := α + Real.sqrt (max β 0) + 1
  let A_b : ℝ := ks ^ 2 * (Y_b + 2 * Emax + G ^ 4)
  let H_b : ℝ := H0 + 2 * ks * Emax * Y_b + 2 * G * A_b
  let V_b : ℝ := Y_b + C₀ + 2 * G + Emax
  (C₀ + V_b + V_b) + (A_b + Emax) + ks ^ 2 * (H_b + A_b) + 1

set_option maxHeartbeats 400000 in
/-- Uniform a priori bounds \eqref{eq:gm} for all test groups with `k ≤ k_*`. -/
theorem apriori_bounds {k_star : ℕ} (hk : k ≤ k_star) :
    let C := gmConst k_star TG.G TG.C₀ TG.Emax
    (∀ i, ∀ t ∈ TG.J, ‖TG.x i t‖ + ‖TG.v i t‖ ≤ C) ∧
    (∀ i, ∫ t in TG.t₀..TG.t₁, ‖TG.uDeriv i t‖ ≤ C) ∧
    (∀ i j, TG.sim i j → ∀ t ∈ TG.J, (TG.N * TG.r i j t)⁻¹ ≤ C) ∧
    (∀ i j, TG.sim i j → TG.I_int i j TG.J ≤ C) := by
  intro C
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
  have hk_le : (k : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hk
  have hG := TG.hG
  have hC₀ := TG.hC₀
  have hEmax := TG.hEmax
  have hN := TG.hN
  have hlen := TG.len_le_one
  let ks : ℝ := (k_star : ℝ)
  let H0 : ℝ := 2 * ks * (TG.C₀ + TG.G) ^ 2 + ks ^ 2 * TG.C₀
  let α : ℝ := 8 * ks * TG.Emax + 8 * TG.G * ks ^ 2
  let β : ℝ := 4 * H0 + 8 * TG.G * ks ^ 2 * (2 * TG.Emax + TG.G ^ 4)
  let Y_b : ℝ := α + Real.sqrt (max β 0) + 1
  let A_b : ℝ := ks ^ 2 * (Y_b + 2 * TG.Emax + TG.G ^ 4)
  let H_b : ℝ := H0 + 2 * ks * TG.Emax * Y_b + 2 * TG.G * A_b
  let V_b : ℝ := Y_b + TG.C₀ + 2 * TG.G + TG.Emax
  have hks_nn : 0 ≤ ks := by positivity
  have hH0_nn : 0 ≤ H0 := by positivity
  have hα_nn : 0 ≤ α := by positivity
  have hβ_nn : 0 ≤ β := by positivity
  have hYb_pos : 0 < Y_b := by positivity
  have hAb_nn : 0 ≤ A_b := by positivity
  have hHb_nn : 0 ≤ H_b := by positivity
  have hVb_nn : 0 ≤ V_b := by positivity
  -- Bound `‖g i t‖ ≤ G` and `N * G^4 * |J| ≤ G^4` (using `N ≥ 3` and `|J| ≤ 1`).
  let g_b : ℝ := TG.G * TG.N ^ (-(1 / 3 : ℝ))
  have hgb_nn : 0 ≤ g_b := mul_nonneg hG (Real.rpow_nonneg hN.le _)
  have hgb_le_G : g_b ≤ TG.G := by
    calc g_b = TG.G * TG.N ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ TG.G * 1 := mul_le_mul_of_nonneg_left TG.N_rpow_neg_third_le_one hG
      _ = TG.G := mul_one _
  have hNg4 : TG.N * g_b ^ 4 * (TG.t₁ - TG.t₀) ≤ TG.G ^ 4 := by
    have hpow : TG.N * g_b ^ 4 = TG.G ^ 4 * TG.N ^ (-(1 / 3 : ℝ)) := by
      have h1 : g_b ^ 4 = TG.G ^ 4 * (TG.N ^ (-(1 / 3 : ℝ))) ^ 4 := mul_pow _ _ 4
      have h2 : (TG.N ^ (-(1 / 3 : ℝ))) ^ 3 = TG.N⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num [Real.rpow_neg_one]
      have h3 : (TG.N ^ (-(1 / 3 : ℝ))) ^ 4 = TG.N⁻¹ * TG.N ^ (-(1 / 3 : ℝ)) := by
        rw [pow_succ, h2]
      rw [h1, h3]; field_simp [ne_of_gt hN]
    rw [hpow]
    have h1 : TG.G ^ 4 * TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.G ^ 4 := by
      calc TG.G ^ 4 * TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.G ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left TG.N_rpow_neg_third_le_one (by positivity)
        _ = TG.G ^ 4 := mul_one _
    have hnn : 0 ≤ TG.G ^ 4 * TG.N ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hN.le _)
    have hdt : 0 ≤ TG.t₁ - TG.t₀ := sub_nonneg.mpr TG.ht
    nlinarith
  -- Bound `H(0) ≤ H0`.
  have hu0_le : ∀ i : Fin k, ‖TG.u i 0‖ ≤ TG.C₀ + TG.G := by
    intro i
    have hv0 := TG.hv_eq i 0 TG.zero_mem_J
    have hu_eq : TG.u i 0 = TG.v i 0 - TG.g i 0 := eq_sub_of_add_eq hv0.symm
    rw [hu_eq]
    calc ‖TG.v i 0 - TG.g i 0‖
        ≤ ‖TG.v i 0‖ + ‖TG.g i 0‖ := norm_sub_le _ _
      _ ≤ TG.C₀ + g_b := add_le_add (by linarith [TG.hinit_xv i, norm_nonneg (TG.x i 0)])
            (TG.hg_bound i 0 TG.zero_mem_J)
      _ ≤ TG.C₀ + TG.G := by linarith
  have huMean0_le : ‖TG.uMean 0‖ ≤ TG.C₀ + TG.G := by
    unfold GroupSystem.uMean
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
    calc (k : ℝ)⁻¹ * ‖∑ i : Fin k, TG.u i 0‖
        ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖TG.u i 0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
      _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, (TG.C₀ + TG.G) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hu0_le i) (inv_nonneg.mpr hk_pos.le)
      _ = TG.C₀ + TG.G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt hk_pos)]
  have hH0_bound : TG.H_val 0 ≤ H0 := by
    have hkin : (1 / 2 : ℝ) * ∑ i : Fin k, ‖TG.u i 0 - TG.uMean 0‖ ^ 2 ≤
        2 * ks * (TG.C₀ + TG.G) ^ 2 := by
      have hterm : ∀ i : Fin k, ‖TG.u i 0 - TG.uMean 0‖ ^ 2 ≤ 4 * (TG.C₀ + TG.G) ^ 2 := by
        intro i
        have h1 : ‖TG.u i 0 - TG.uMean 0‖ ≤ 2 * (TG.C₀ + TG.G) := by
          calc ‖TG.u i 0 - TG.uMean 0‖ ≤ ‖TG.u i 0‖ + ‖TG.uMean 0‖ := norm_sub_le _ _
            _ ≤ (TG.C₀ + TG.G) + (TG.C₀ + TG.G) := add_le_add (hu0_le i) huMean0_le
            _ = 2 * (TG.C₀ + TG.G) := by ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [show (2 * (TG.C₀ + TG.G)) ^ 2 = 4 * (TG.C₀ + TG.G) ^ 2 by ring]
      have hsum : ∑ i : Fin k, ‖TG.u i 0 - TG.uMean 0‖ ^ 2 ≤ (k : ℝ) * (4 * (TG.C₀ + TG.G) ^ 2) := by
        calc ∑ i : Fin k, ‖TG.u i 0 - TG.uMean 0‖ ^ 2
            ≤ ∑ _i : Fin k, (4 * (TG.C₀ + TG.G) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
          _ = (k : ℝ) * (4 * (TG.C₀ + TG.G) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hks_mul : (k : ℝ) * (4 * (TG.C₀ + TG.G) ^ 2) ≤ ks * (4 * (TG.C₀ + TG.G) ^ 2) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
      linarith
    have hpot : TG.N⁻¹ * TG.S_nu 1 0 ≤ ks ^ 2 * TG.C₀ := by
      unfold GroupSystem.S_nu
      simp only [pow_one]
      have hterm : ∀ p ∈ TG.simPairs, (TG.r p.1 p.2 0)⁻¹ ≤ TG.C₀ * TG.N := by
        intro p hp
        have hsim := TG.mem_simPairs.mp hp
        have hsep0 := TG.hinit_sep p.1 p.2 hsim.1 hsim.2
        have h1 := inv_anti₀ (inv_pos.mpr (mul_pos hC₀ hN)) hsep0
        rwa [inv_inv] at h1
      have hsum : ∑ p ∈ TG.simPairs, (TG.r p.1 p.2 0)⁻¹ ≤ (TG.simPairs.card : ℝ) * (TG.C₀ * TG.N) := by
        calc ∑ p ∈ TG.simPairs, (TG.r p.1 p.2 0)⁻¹
            ≤ ∑ _p ∈ TG.simPairs, (TG.C₀ * TG.N) := Finset.sum_le_sum hterm
          _ = (TG.simPairs.card : ℝ) * (TG.C₀ * TG.N) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (TG.simPairs.card : ℝ) ≤ ks ^ 2 :=
        TG.card_simPairs_le.trans (pow_le_pow_left₀ hk_pos.le hk_le 2)
      have h1 : TG.N⁻¹ * ((1 / 2 : ℝ) * ∑ p ∈ TG.simPairs, (TG.r p.1 p.2 0)⁻¹) ≤
          TG.N⁻¹ * ((1 / 2 : ℝ) * (ks ^ 2 * (TG.C₀ * TG.N))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (inv_nonneg.mpr hN.le)
        exact hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
      have hcalc : TG.N⁻¹ * ((1 / 2 : ℝ) * (ks ^ 2 * (TG.C₀ * TG.N))) = (1 / 2 : ℝ) * ks ^ 2 * TG.C₀ := by
        field_simp [ne_of_gt hN]
      rw [hcalc] at h1
      have : 0 ≤ ks ^ 2 * TG.C₀ := by positivity
      linarith
    unfold GroupSystem.H_val
    linarith
  -- Compute `Y = max_{J, i, j} ‖u_i - u_j‖` and apply Step 3 (`Virial.lean`).
  have hF_diff : ∀ i j : Fin k, ∀ t ∈ TG.J, ‖TG.F i t - TG.F j t‖ ≤ 2 * TG.Emax := by
    intro i j t ht
    calc ‖TG.F i t - TG.F j t‖ ≤ ‖TG.F i t‖ + ‖TG.F j t‖ := norm_sub_le _ _
      _ ≤ TG.Emax + TG.Emax := add_le_add (TG.hF_bound i t ht) (TG.hF_bound j t ht)
      _ = 2 * TG.Emax := by ring
  let Φ : ℝ := ∫ t in TG.t₀..TG.t₁, (2 * TG.Emax + ∑ i : Fin k, ‖TG.B i t‖)
  have hΦ_le : Φ ≤ 2 * TG.Emax := by
    have hB0 : ∀ t, (2 * TG.Emax + ∑ i : Fin k, ‖TG.B i t‖) = 2 * TG.Emax := by
      intro t; simp [TG.hB_zero]
    unfold Φ
    simp_rw [hB0]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [sub_nonneg.mpr TG.ht]
  have hΦ_nn : 0 ≤ Φ := by
    refine intervalIntegral.integral_nonneg TG.ht fun t _ => ?_
    have : 0 ≤ ∑ i : Fin k, ‖TG.B i t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  -- Obtain `Y` attaining the maximum of `‖u_i - u_j‖` on `J`.
  have hmax_pair : ∀ p : Fin k × Fin k,
      ∃ t ∈ TG.J, ∀ s ∈ TG.J, ‖TG.u p.1 s - TG.u p.2 s‖ ≤ ‖TG.u p.1 t - TG.u p.2 t‖ := by
    intro p
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, TG.zero_mem_J⟩
      (((TG.hu_cont p.1).sub (TG.hu_cont p.2)).norm)
    exact ⟨t, ht, fun s hs => hmax hs⟩
  choose tmax htmax_mem htmax_ge using hmax_pair
  obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => ‖TG.u p.1 (tmax p) - TG.u p.2 (tmax p)‖)
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let Y : ℝ := ‖TG.u p₀.1 (tmax p₀) - TG.u p₀.2 (tmax p₀)‖
  have hY_nn : 0 ≤ Y := norm_nonneg _
  have hY_le : ∀ i j : Fin k, ∀ t ∈ TG.J, ‖TG.u i t - TG.u j t‖ ≤ Y := fun i j t ht =>
    (htmax_ge (i, j) t ht).trans (hp₀_max (i, j) (Finset.mem_univ _))
  have hA_raw := TG.virial_A_bound hY_nn hgb_nn hY_le TG.hg_bound intervalIntegrable_const hF_diff
  have hA_Y : TG.A_val ≤ ks ^ 2 * (Y + 2 * TG.Emax + TG.G ^ 4) := by
    have hk2 : (k : ℝ) ^ 2 ≤ ks ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le 2
    have h1 : Y + Φ + TG.N * g_b ^ 4 * (TG.t₁ - TG.t₀) ≤ Y + 2 * TG.Emax + TG.G ^ 4 := by linarith
    have hdt_nn : 0 ≤ TG.t₁ - TG.t₀ := sub_nonneg.mpr TG.ht
    calc TG.A_val ≤ (k : ℝ) ^ 2 * (Y + Φ + TG.N * g_b ^ 4 * (TG.t₁ - TG.t₀)) := hA_raw
      _ ≤ ks ^ 2 * (Y + 2 * TG.Emax + TG.G ^ 4) :=
        mul_le_mul hk2 h1 (by positivity) (by positivity)
  -- Quadratic inequality `Y² ≤ α Y + β` implies `Y ≤ Y_b`.
  have hY_bound : Y ≤ Y_b := by
    have hH_tY : Y ^ 2 ≤ 4 * TG.H_val (tmax p₀) := TG.norm_u_sub_sq_le_four_H p₀.1 p₀.2 (tmax p₀)
    have hosc := TG.H_osc_bound hY_nn hgb_nn hY_le TG.hg_bound intervalIntegrable_const hF_diff
      TG.zero_mem_J (htmax_mem p₀)
    have hHtY_le : TG.H_val (tmax p₀) ≤ H0 + 2 * ks * TG.Emax * Y +
        2 * TG.G * (ks ^ 2 * (Y + 2 * TG.Emax + TG.G ^ 4)) := by
      have h1 : (k : ℝ) * Y * Φ ≤ 2 * ks * TG.Emax * Y := by
        have hkY : (k : ℝ) * Y ≤ ks * Y := mul_le_mul_of_nonneg_right hk_le hY_nn
        have hstep := mul_le_mul hkY hΦ_le hΦ_nn (mul_nonneg hks_nn hY_nn)
        linarith [show ks * Y * (2 * TG.Emax) = 2 * ks * TG.Emax * Y by ring]
      have h2 : 2 * g_b * TG.A_val ≤ 2 * TG.G * (ks ^ 2 * (Y + 2 * TG.Emax + TG.G ^ 4)) :=
        mul_le_mul (by linarith) hA_Y TG.A_val_nonneg (by positivity)
      linarith [le_abs_self (TG.H_val (tmax p₀) - TG.H_val 0)]
    have hquad : Y ^ 2 ≤ α * Y + β := by
      unfold α β; linarith
    by_contra hgt
    push Not at hgt
    have hsq_sqrt : Real.sqrt (max β 0) ^ 2 = max β 0 := Real.sq_sqrt (le_max_right _ _)
    have h1 : α + Real.sqrt (max β 0) < Y := by unfold Y_b at hgt; linarith
    have h2 : Y ^ 2 > α * Y + β := by
      have hsqrt_nn : 0 ≤ Real.sqrt (max β 0) := Real.sqrt_nonneg _
      have h3 : (α + Real.sqrt (max β 0)) ^ 2 < Y ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have h4 : α * Y < Y * (Y - Real.sqrt (max β 0)) := by nlinarith
      nlinarith [le_max_left β 0]
    linarith
  have hA_bound : TG.A_val ≤ A_b := by
    calc TG.A_val ≤ ks ^ 2 * (Y + 2 * TG.Emax + TG.G ^ 4) := hA_Y
      _ ≤ A_b := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ks)
  have hH_bound : ∀ t ∈ TG.J, TG.H_val t ≤ H_b := by
    intro t ht
    have hosc := TG.H_osc_bound hY_nn hgb_nn hY_le TG.hg_bound intervalIntegrable_const hF_diff
      TG.zero_mem_J ht
    have h1 : (k : ℝ) * Y * Φ ≤ 2 * ks * TG.Emax * Y_b := by
      have hkY : (k : ℝ) * Y ≤ ks * Y_b := mul_le_mul hk_le hY_bound hY_nn hks_nn
      have hstep := mul_le_mul hkY hΦ_le hΦ_nn (mul_nonneg hks_nn hYb_pos.le)
      linarith [show ks * Y_b * (2 * TG.Emax) = 2 * ks * TG.Emax * Y_b by ring]
    have h2 : 2 * g_b * TG.A_val ≤ 2 * TG.G * A_b :=
      mul_le_mul (by linarith) hA_bound TG.A_val_nonneg (by positivity)
    linarith [le_abs_self (TG.H_val t - TG.H_val 0)]
  -- Bound `‖uMean t‖ ≤ C₀ + G + Emax`, hence `‖v i t‖ ≤ V_b` and `‖x i t‖ ≤ C₀ + V_b`.
  have hv_bound : ∀ i : Fin k, ∀ t ∈ TG.J, ‖TG.v i t‖ ≤ V_b := by
    intro i t ht
    have ht0 : (0 : ℝ) ≤ t := TG.ht₀ ▸ ht.1
    have huMean_diff : TG.uMean t - TG.uMean 0 =
        (k : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.F l s := by
      have hsum_F_int : ∀ l : Fin k, IntervalIntegrable (TG.F l) volume 0 t := fun l =>
        (TG.hF_int l).mono_set
          (by rw [uIcc_of_le ht0, uIcc_of_le TG.ht, TG.ht₀]; exact Icc_subset_Icc le_rfl ht.2)
      have hsum_u : ∑ l : Fin k, (TG.u l t - TG.u l 0) =
          ∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.uDeriv l s := by
        have hint : ∀ l : Fin k, IntervalIntegrable (TG.uDeriv l) volume 0 t := fun l =>
          (TG.uDeriv_intervalIntegrable l).mono_set
            (by rw [uIcc_of_le ht0, uIcc_of_le TG.ht, TG.ht₀]; exact Icc_subset_Icc le_rfl ht.2)
        have h1 : ∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.uDeriv l s =
            ∑ l : Fin k, ∫ s in (0 : ℝ)..t, TG.uDeriv l s := by
          classical
          have hgen : ∀ s_set : Finset (Fin k),
              ∫ s in (0 : ℝ)..t, ∑ l ∈ s_set, TG.uDeriv l s =
              ∑ l ∈ s_set, ∫ s in (0 : ℝ)..t, TG.uDeriv l s := by
            intro s_set
            induction s_set using Finset.induction_on with
            | empty => simp
            | insert c s_rem hc ih =>
              have hrem : IntervalIntegrable (fun s => ∑ l ∈ s_rem, TG.uDeriv l s) volume 0 t := by
                clear ih hc
                induction s_rem using Finset.induction_on with
                | empty => simp
                | insert d s2 hd ih2 => simpa only [Finset.sum_insert hd] using (hint d).add ih2
              simp_rw [Finset.sum_insert hc]
              rw [intervalIntegral.integral_add (hint c) hrem, ih]
          exact hgen Finset.univ
        rw [h1]
        exact Finset.sum_congr rfl fun l _ => TG.hu_int l 0 TG.zero_mem_J t ht
      have hsum_coul_zero : ∀ s : ℝ, ∑ l : Fin k, TG.uDeriv l s = ∑ l : Fin k, TG.F l s := by
        intro s
        have h1 : ∀ l : Fin k, TG.uDeriv l s = TG.coulombForce l s + TG.F l s := by
          intro l; simp [GroupSystem.uDeriv, GroupSystem.coulombForce, TG.hB_zero]
        simp_rw [h1, Finset.sum_add_distrib]
        have hF0 : ∑ l : Fin k, TG.coulombForce l s = 0 := by
          simp only [GroupSystem.coulombForce, ← Finset.smul_sum]
          have h0 : ∑ l : Fin k, ∑ j ∈ TG.partners l, coulombK (TG.x l s - TG.x j s) = 0 := by
            have hsig :
                ∑ l : Fin k, ∑ j ∈ TG.partners l, coulombK (TG.x l s - TG.x j s) =
                ∑ p ∈ TG.simPairs, coulombK (TG.x p.1 s - TG.x p.2 s) := by
              rw [Finset.sum_sigma']
              refine Finset.sum_nbij (fun q => (q.1, q.2)) ?_ ?_ ?_ ?_
              · intro q hq; simp only [Finset.mem_sigma, TG.mem_partners] at hq; exact TG.mem_simPairs.mpr hq.2
              · intro q₁ _ q₂ _ h; rcases q₁ with ⟨i₁, j₁⟩; rcases q₂ with ⟨i₂, j₂⟩
                simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
              · intro p hp; refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, TG.mem_partners]
                exact TG.mem_simPairs.mp (Finset.mem_coe.mp hp)
              · intro _ _; rfl
            rw [hsig]
            have hneg : ∑ p ∈ TG.simPairs, coulombK (TG.x p.1 s - TG.x p.2 s) =
                -∑ p ∈ TG.simPairs, coulombK (TG.x p.1 s - TG.x p.2 s) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; exact TG.mem_simPairs.mpr (TG.sim_symm (TG.mem_simPairs.mp hp))
              · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro p hp; exact ⟨(p.2, p.1), TG.mem_simPairs.mpr (TG.sim_symm (TG.mem_simPairs.mp hp)), by simp⟩
              · intro p _; dsimp only
                have : TG.x p.2 s - TG.x p.1 s = -(TG.x p.1 s - TG.x p.2 s) := by abel
                rw [this, coulombK_neg, neg_neg]
            have h2 : (2 : ℝ) • ∑ p ∈ TG.simPairs, coulombK (TG.x p.1 s - TG.x p.2 s) = 0 := by
              rw [two_smul]; conv_lhs => arg 2; rw [hneg]
              abel
            exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
          rw [h0, smul_zero]
        rw [hF0, zero_add]
      unfold GroupSystem.uMean
      rw [← smul_sub, ← Finset.sum_sub_distrib, hsum_u]
      simp_rw [hsum_coul_zero]
    have huMean_t : ‖TG.uMean t‖ ≤ TG.C₀ + TG.G + TG.Emax := by
      have hdiff_le : ‖TG.uMean t - TG.uMean 0‖ ≤ TG.Emax := by
        rw [huMean_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
        have hint_sumF : IntervalIntegrable (fun s => ‖∑ l : Fin k, TG.F l s‖) volume 0 t := by
          have h1 : IntervalIntegrable (fun s => ∑ l : Fin k, TG.F l s) volume 0 t := by
            classical
            have hgen : ∀ s_set : Finset (Fin k),
                IntervalIntegrable (fun s => ∑ l ∈ s_set, TG.F l s) volume 0 t := by
              intro s_set
              induction s_set using Finset.induction_on with
              | empty => simp
              | insert c s_rem hc ih =>
                have hc_int : IntervalIntegrable (TG.F c) volume 0 t :=
                  (TG.hF_int c).mono_set
                    (by rw [uIcc_of_le ht0, uIcc_of_le TG.ht, TG.ht₀]; exact Icc_subset_Icc le_rfl ht.2)
                simpa only [Finset.sum_insert hc] using hc_int.add ih
            exact hgen Finset.univ
          exact h1.norm
        have hF_norm : ∀ s ∈ Icc (0 : ℝ) t, ‖∑ l : Fin k, TG.F l s‖ ≤ (k : ℝ) * TG.Emax := by
          intro s hs
          have hsJ : s ∈ TG.J := by
            change s ∈ Icc TG.t₀ TG.t₁; rw [TG.ht₀]; exact ⟨hs.1, hs.2.trans ht.2⟩
          calc ‖∑ l : Fin k, TG.F l s‖ ≤ ∑ l : Fin k, ‖TG.F l s‖ := norm_sum_le _ _
            _ ≤ ∑ _l : Fin k, TG.Emax := Finset.sum_le_sum fun l _ => TG.hF_bound l s hsJ
            _ = (k : ℝ) * TG.Emax := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hint_le : ‖∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.F l s‖ ≤ (k : ℝ) * TG.Emax := by
          calc ‖∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.F l s‖
              ≤ ∫ s in (0 : ℝ)..t, ‖∑ l : Fin k, TG.F l s‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht0
            _ ≤ ∫ _s in (0 : ℝ)..t, ((k : ℝ) * TG.Emax) :=
                intervalIntegral.integral_mono_on ht0 hint_sumF intervalIntegrable_const hF_norm
            _ = t * ((k : ℝ) * TG.Emax) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            _ ≤ 1 * ((k : ℝ) * TG.Emax) :=
                mul_le_mul_of_nonneg_right (ht.2.trans TG.s_le_one) (by positivity)
            _ = (k : ℝ) * TG.Emax := one_mul _
        calc (k : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..t, ∑ l : Fin k, TG.F l s‖
            ≤ (k : ℝ)⁻¹ * ((k : ℝ) * TG.Emax) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hk_pos.le)
          _ = TG.Emax := inv_mul_cancel_left₀ (ne_of_gt hk_pos) _
      have : TG.uMean t = TG.uMean 0 + (TG.uMean t - TG.uMean 0) := by abel
      rw [this]
      linarith [norm_add_le (TG.uMean 0) (TG.uMean t - TG.uMean 0)]
    have hu_mean_le : ‖TG.u i t - TG.uMean t‖ ≤ Y := by
      have heq : TG.u i t - TG.uMean t = (k : ℝ)⁻¹ • ∑ l : Fin k, (TG.u i t - TG.u l t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
        rfl
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
      calc (k : ℝ)⁻¹ * ‖∑ l : Fin k, (TG.u i t - TG.u l t)‖
          ≤ (k : ℝ)⁻¹ * ∑ l : Fin k, ‖TG.u i t - TG.u l t‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
        _ ≤ (k : ℝ)⁻¹ * ∑ _l : Fin k, Y :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hY_le i l t ht) (inv_nonneg.mpr hk_pos.le)
        _ = Y := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt hk_pos)]
    rw [TG.hv_eq i t ht]
    have hu_t : ‖TG.u i t‖ ≤ Y + (TG.C₀ + TG.G + TG.Emax) := by
      have : TG.u i t = (TG.u i t - TG.uMean t) + TG.uMean t := by abel
      rw [this]
      linarith [norm_add_le (TG.u i t - TG.uMean t) (TG.uMean t)]
    have hg_t : ‖TG.g i t‖ ≤ TG.G := (TG.hg_bound i t ht).trans hgb_le_G
    calc ‖TG.u i t + TG.g i t‖ ≤ ‖TG.u i t‖ + ‖TG.g i t‖ := norm_add_le _ _
      _ ≤ V_b := by unfold V_b; linarith
  -- Assemble all four bounds of \eqref{eq:gm}.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t ht
    have ht0 : (0 : ℝ) ≤ t := TG.ht₀ ▸ ht.1
    have hx_t : ‖TG.x i t‖ ≤ TG.C₀ + V_b := by
      have hdiff := TG.hx_int i 0 TG.zero_mem_J t ht
      have h1 : ‖TG.x i t - TG.x i 0‖ ≤ V_b := by
        rw [hdiff]
        calc ‖∫ s in (0 : ℝ)..t, TG.v i s‖
            ≤ ∫ s in (0 : ℝ)..t, ‖TG.v i s‖ := intervalIntegral.norm_integral_le_integral_norm ht0
          _ ≤ ∫ _s in (0 : ℝ)..t, V_b :=
              intervalIntegral.integral_mono_on ht0
                (TG.hv_intervalIntegrable i ht0 TG.zero_mem_J ht).norm
                intervalIntegrable_const fun s hs =>
                  hv_bound i s (by change s ∈ Icc TG.t₀ TG.t₁; rw [TG.ht₀]; exact ⟨hs.1, hs.2.trans ht.2⟩)
          _ = t * V_b := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          _ ≤ 1 * V_b := mul_le_mul_of_nonneg_right (ht.2.trans TG.s_le_one) hVb_nn
          _ = V_b := one_mul _
      have : TG.x i t = TG.x i 0 + (TG.x i t - TG.x i 0) := by abel
      rw [this]
      linarith [norm_add_le (TG.x i 0) (TG.x i t - TG.x i 0), TG.hinit_xv i, norm_nonneg (TG.v i 0)]
    have hvt := hv_bound i t ht
    have hC_ge : TG.C₀ + V_b + V_b ≤ C := by
      change TG.C₀ + V_b + V_b ≤ (TG.C₀ + V_b + V_b) + (A_b + TG.Emax) + ks ^ 2 * (H_b + A_b) + 1
      have : 0 ≤ ks ^ 2 * (H_b + A_b) := by positivity
      linarith
    linarith
  · intro i
    have hpt : ∀ t ∈ TG.J, ‖TG.uDeriv i t‖ ≤ TG.N⁻¹ * TG.S_nu 2 t + TG.Emax := by
      intro t ht
      have hsingle : ‖TG.coulombForce i t‖ ≤ TG.N⁻¹ * TG.S_nu 2 t := by
        unfold GroupSystem.coulombForce
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
        calc ‖∑ l ∈ TG.partners i, coulombK (TG.x i t - TG.x l t)‖
            ≤ ∑ l ∈ TG.partners i, ‖coulombK (TG.x i t - TG.x l t)‖ := norm_sum_le _ _
          _ = ∑ l ∈ TG.partners i, (TG.r i l t ^ 2)⁻¹ :=
              Finset.sum_congr rfl fun l _ => norm_coulombK _
          _ ≤ TG.S_nu 2 t := by
              let s₁ : Finset (Fin k × Fin k) := (TG.partners i).image (fun l => (i, l))
              let s₂ : Finset (Fin k × Fin k) := (TG.partners i).image (fun l => (l, i))
              have hdisj : Disjoint s₁ s₂ := by
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                rw [Finset.mem_image] at hp1 hp2
                rcases hp1 with ⟨l₁, hl₁, rfl⟩
                rcases hp2 with ⟨l₂, _, h2⟩
                exact (TG.mem_partners.mp hl₁).2 (congrArg Prod.snd h2)
              have hsub : s₁ ∪ s₂ ⊆ TG.simPairs := by
                intro p hp
                rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
                rcases hp with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
                · exact TG.mem_simPairs.mpr (TG.mem_partners.mp hl)
                · exact TG.mem_simPairs.mpr (TG.sim_symm (TG.mem_partners.mp hl))
              have hle := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun p : Fin k × Fin k => (TG.r p.1 p.2 t ^ 2)⁻¹) hsub
                fun p _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg (TG.x p.1 t - TG.x p.2 t)) 2)
              rw [Finset.sum_union hdisj,
                Finset.sum_image (f := fun p : Fin k × Fin k => (TG.r p.1 p.2 t ^ 2)⁻¹)
                  (fun _ _ _ _ h => congrArg Prod.snd h),
                Finset.sum_image (f := fun p : Fin k × Fin k => (TG.r p.1 p.2 t ^ 2)⁻¹)
                  (fun _ _ _ _ h => congrArg Prod.fst h)] at hle
              have heq2 : ∑ l ∈ TG.partners i, (TG.r l i t ^ 2)⁻¹ =
                  ∑ l ∈ TG.partners i, (TG.r i l t ^ 2)⁻¹ :=
                Finset.sum_congr rfl fun l _ => by simp [GroupSystem.r, norm_sub_rev]
              rw [heq2] at hle
              unfold GroupSystem.S_nu; linarith
      have hu_eq : TG.uDeriv i t = TG.coulombForce i t + TG.F i t := by
        simp [GroupSystem.uDeriv, GroupSystem.coulombForce, TG.hB_zero]
      rw [hu_eq]
      calc ‖TG.coulombForce i t + TG.F i t‖ ≤ ‖TG.coulombForce i t‖ + ‖TG.F i t‖ := norm_add_le _ _
        _ ≤ TG.N⁻¹ * TG.S_nu 2 t + TG.Emax := add_le_add hsingle (TG.hF_bound i t ht)
    have hint_rhs : IntervalIntegrable (fun t => TG.N⁻¹ * TG.S_nu 2 t + TG.Emax) volume TG.t₀ TG.t₁ :=
      ((TG.S_nu_intervalIntegrable 2).const_mul TG.N⁻¹).add intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on TG.ht (TG.uDeriv_intervalIntegrable i).norm hint_rhs hpt
    rw [intervalIntegral.integral_add ((TG.S_nu_intervalIntegrable 2).const_mul TG.N⁻¹) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
    have h1 : (TG.t₁ - TG.t₀) * TG.Emax ≤ TG.Emax := by
      simpa using mul_le_mul_of_nonneg_right TG.len_le_one TG.hEmax
    have hC_ge : A_b + TG.Emax ≤ C := by
      change A_b + TG.Emax ≤ (TG.C₀ + V_b + V_b) + (A_b + TG.Emax) + ks ^ 2 * (H_b + A_b) + 1
      have : 0 ≤ ks ^ 2 * (H_b + A_b) := by positivity
      linarith
    have hA_eq : TG.N⁻¹ * ∫ x in TG.t₀..TG.t₁, TG.S_nu 2 x = TG.A_val := rfl
    rw [hA_eq] at hle
    exact hle.trans ((add_le_add hA_bound h1).trans hC_ge)
  · intro i j hsim t ht
    have hS1_ge : (TG.r i j t)⁻¹ ≤ TG.S_nu 1 t := by
      have hne_pair : (i, j) ≠ (j, i) := fun h => hsim.2 (congrArg Prod.fst h)
      have hsub : ({(i, j), (j, i)} : Finset (Fin k × Fin k)) ⊆ TG.simPairs := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact TG.mem_simPairs.mpr hsim
        · exact TG.mem_simPairs.mpr (TG.sim_symm hsim)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun q : Fin k × Fin k => (TG.r q.1 q.2 t ^ 1)⁻¹) hsub
        fun q _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg (TG.x q.1 t - TG.x q.2 t)) 1)
      rw [Finset.sum_pair hne_pair] at hle
      have hrev : TG.r j i t = TG.r i j t := norm_sub_rev _ _
      unfold GroupSystem.S_nu
      simp only [pow_one, hrev] at hle ⊢
      linarith
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * ∑ l : Fin k, ‖TG.u l t - TG.uMean t‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (TG.N * TG.r i j t)⁻¹ ≤ TG.H_val t := by
      rw [mul_inv]
      have hpot := mul_le_mul_of_nonneg_left hS1_ge (inv_nonneg.mpr hN.le)
      unfold GroupSystem.H_val
      linarith
    have h2 := h1.trans (hH_bound t ht)
    have h1_le_ks : (1 : ℝ) ≤ ks := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      linarith
    have hks1 : (1 : ℝ) ≤ ks ^ 2 := one_le_pow₀ h1_le_ks
    have hC_ge : H_b ≤ C := by
      change H_b ≤ (TG.C₀ + V_b + V_b) + (A_b + TG.Emax) + ks ^ 2 * (H_b + A_b) + 1
      have hterm : H_b ≤ ks ^ 2 * (H_b + A_b) := by
        calc H_b = 1 * H_b := (one_mul _).symm
          _ ≤ ks ^ 2 * (H_b + A_b) := mul_le_mul hks1 (by linarith only [hAb_nn]) hHb_nn (sq_nonneg ks)
      linarith only [hC₀, hVb_nn, hAb_nn, hEmax, hterm]
    exact h2.trans hC_ge
  · intro i j hsim
    have hpt : ∀ t ∈ TG.J, (TG.r i j t ^ 2)⁻¹ ≤ TG.S_nu 2 t := by
      intro t _
      have hne_pair : (i, j) ≠ (j, i) := fun h => hsim.2 (congrArg Prod.fst h)
      have hsub : ({(i, j), (j, i)} : Finset (Fin k × Fin k)) ⊆ TG.simPairs := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact TG.mem_simPairs.mpr hsim
        · exact TG.mem_simPairs.mpr (TG.sim_symm hsim)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun q : Fin k × Fin k => (TG.r q.1 q.2 t ^ 2)⁻¹) hsub
        fun q _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg (TG.x q.1 t - TG.x q.2 t)) 2)
      rw [Finset.sum_pair hne_pair] at hle
      have hrev : TG.r j i t = TG.r i j t := norm_sub_rev _ _
      unfold GroupSystem.S_nu
      rw [hrev] at hle
      linarith
    have hint_r : IntervalIntegrable (fun t => (TG.r i j t ^ 2)⁻¹) volume TG.t₀ TG.t₁ := by
      refine ContinuousOn.intervalIntegrable_of_Icc TG.ht ?_
      exact (((TG.hx_cont i).sub (TG.hx_cont j)).norm.pow 2).inv₀ fun t ht =>
        pow_ne_zero 2 (ne_of_gt (TG.hsep i j hsim.1 hsim.2 t ht))
    have hle := intervalIntegral.integral_mono_on TG.ht hint_r (TG.S_nu_intervalIntegrable 2) hpt
    have hI_eq : TG.I_int i j TG.J = TG.N⁻¹ * ∫ t in TG.t₀..TG.t₁, (TG.r i j t ^ 2)⁻¹ := by
      unfold I_int GroupSystem.J
      rw [intervalIntegral.integral_of_le TG.ht, ← setIntegral_congr_set Ioc_ae_eq_Icc]
    rw [hI_eq]
    have h1 : TG.N⁻¹ * ∫ t in TG.t₀..TG.t₁, (TG.r i j t ^ 2)⁻¹ ≤ TG.A_val :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN.le)
    have h2 := h1.trans hA_bound
    have hC_ge : A_b ≤ C := by
      change A_b ≤ (TG.C₀ + V_b + V_b) + (A_b + TG.Emax) + ks ^ 2 * (H_b + A_b) + 1
      have hterm : 0 ≤ ks ^ 2 * (H_b + A_b) := mul_nonneg (sq_nonneg ks) (add_nonneg hHb_nn hAb_nn)
      linarith only [hC₀, hVb_nn, hEmax, hterm]
    exact h2.trans hC_ge

/-! ### Step 2 & Step 3 of Lemma 1.2: Dyadic shell distribution and weighted impulse bounds -/

/-- Lemma 1.2 (`l:weight`): uniform a priori bounds \eqref{eq:gm}, dyadic shell distribution bound
\eqref{eq:distfn}, and weighted/singular impulse inequalities \eqref{eq:impulse}. -/
theorem lemma_1_2_with_scale_impulse (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        -- (1) Uniform a priori bounds \eqref{eq:gm}
        (∀ i, ∀ t ∈ TG.J, ‖TG.x i t‖ + ‖TG.v i t‖ ≤ C) ∧
        (∀ i, ∫ t in TG.t₀..TG.t₁, ‖TG.uDeriv i t‖ ≤ C) ∧
        (∀ i j, TG.sim i j → ∀ t ∈ TG.J, (TG.N * TG.r i j t)⁻¹ ≤ C) ∧
        (∀ i j, TG.sim i j → TG.I_int i j TG.J ≤ C) ∧
        -- (2) Weighted & singular impulse bounds \eqref{eq:impulse}
        (∀ i j, TG.sim i j → ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ TG.J →
          (TG.I_int i j J') ^ 2 ≤ C * TG.W_int i j J' / TG.N ∧
          TG.I_int i j J' ≤ C * (TG.D_int i j J' / TG.N) ^ ((1 : ℝ) / 3)) ∧
        (∀ i j, TG.sim i j → ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ TG.J →
          ∀ U : ℝ, 0 ≤ U → (∀ t ∈ J', TG.qScale i j t ≤ U) →
            TG.I_int i j J' ≤ C * U) := by
  let C_gm : ℝ := gmConst k_star G C₀ Emax
  have hC_gm_pos : 0 < C_gm := by
    unfold C_gm gmConst
    have h1 : 0 ≤ (k_star : ℝ) := by positivity
    have h2 : 0 ≤ 2 * (k_star : ℝ) * (C₀ + G) ^ 2 + (k_star : ℝ) ^ 2 * C₀ := by positivity
    have h3 : 0 ≤ 8 * (k_star : ℝ) * Emax + 8 * G * (k_star : ℝ) ^ 2 := by positivity
    have h4 : 0 ≤ 4 * (2 * (k_star : ℝ) * (C₀ + G) ^ 2 + (k_star : ℝ) ^ 2 * C₀) +
        8 * G * (k_star : ℝ) ^ 2 * (2 * Emax + G ^ 4) := by positivity
    have h5 : 0 ≤ (8 * (k_star : ℝ) * Emax + 8 * G * (k_star : ℝ) ^ 2) +
        Real.sqrt (max (4 * (2 * (k_star : ℝ) * (C₀ + G) ^ 2 + (k_star : ℝ) ^ 2 * C₀) +
          8 * G * (k_star : ℝ) ^ 2 * (2 * Emax + G ^ 4)) 0) + 1 := by positivity
    positivity
  let c_r : ℝ := min 1 C_gm⁻¹
  have hc_r_pos : 0 < c_r := lt_min one_pos (inv_pos.mpr hC_gm_pos)
  let a_occ : ℝ := min (1 / 6 : ℝ) (c_r / 36)
  have ha_occ_pos : 0 < a_occ := lt_min (by norm_num) (by positivity)
  obtain ⟨C_occ, hC_occ⟩ := proposition_1_1 k_star L₀ G 0 a_occ hL₀ hG le_rfl ha_occ_pos
  let C_dist : ℝ := max 6 (6 * (C_occ : ℝ))
  have hC_dist_pos : 0 < C_dist := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Constants for `I(J')^2 ≤ C_W * W(J') / N` and `I(J') ≤ C_D * (D(J') / N)^(1/3)`.
  let C_1 : ℝ := 4 * C_dist / c_r
  let C_2 : ℝ := Real.sqrt (8 * C_dist)
  let C_W : ℝ := 2 * (8 * C_dist) / (Real.log 2) ^ 2
  let C_D : ℝ := 2 * C_1 + 4 * C_2
  let C_tot : ℝ := max C_gm (max C_W (max C_D (max 1 (4 * C_1))))
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hEmax_eq
  have hN : 0 < TG.N := TG.hN
  obtain ⟨hgm_xv, hgm_u, hgm_r, hgm_I⟩ := TG.apriori_bounds hk
  rw [hG_eq, hC₀_eq, hEmax_eq] at hgm_xv hgm_u hgm_r hgm_I
  have hCgm_le : C_gm ≤ C_tot := le_max_left _ _
  refine ⟨fun i t ht => (hgm_xv i t ht).trans hCgm_le,
    fun i => (hgm_u i).trans hCgm_le,
    fun i j hsim t ht => (hgm_r i j hsim t ht).trans hCgm_le,
    fun i j hsim => (hgm_I i j hsim).trans hCgm_le, ?_⟩
  suffices h : ∀ i j, TG.sim i j → ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ TG.J →
      ((TG.I_int i j J') ^ 2 ≤ C_tot * TG.W_int i j J' / TG.N ∧
        TG.I_int i j J' ≤ C_tot * (TG.D_int i j J' / TG.N) ^ ((1 : ℝ) / 3)) ∧
      (∀ U : ℝ, 0 ≤ U → (∀ t ∈ J', TG.qScale i j t ≤ U) →
        TG.I_int i j J' ≤ C_tot * U) by
    exact ⟨fun i j hij J' hJ hsub => (h i j hij J' hJ hsub).1,
      fun i j hij J' hJ hsub => (h i j hij J' hJ hsub).2⟩
  intro i j hsim J' hJ'_meas hJ'_sub
  -- Auxiliary: continuous positive `r` on compact `J` gives integrability of `r⁻²`, `r⁻³`, and `W` integrand.
  have hr_cont : ContinuousOn (TG.r i j) TG.J := ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hr_pos_J : ∀ t ∈ TG.J, 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2
  have hq_cont : ContinuousOn (TG.qScale i j) TG.J := TG.qScale_continuousOn hsim
  have hq_pos_J : ∀ t ∈ TG.J, 0 < TG.qScale i j t := fun t ht => TG.qScale_pos hsim ht
  -- Measurability on `J'` via indicator / `r_eff` that agrees with `r` on `J`.
  classical
  let r_eff : ℝ → ℝ := fun t => if t ∈ TG.J then TG.r i j t else 1
  have hr_eff_meas : Measurable r_eff :=
    (hr_cont.measurable_piecewise (continuousOn_const) measurableSet_Icc)
  have hr_eff_eq : ∀ t ∈ TG.J, r_eff t = TG.r i j t := fun t ht => by simp [r_eff, ht]
  have hr_eff_pos : ∀ t ∈ J', 0 < r_eff t := fun t ht => by
    rw [hr_eff_eq t (hJ'_sub ht)]; exact hr_pos_J t (hJ'_sub ht)
  let q_eff : ℝ → ℝ := fun t => if t ∈ TG.J then TG.qScale i j t else 1
  have hq_eff_meas : Measurable q_eff :=
    (hq_cont.measurable_piecewise (continuousOn_const) measurableSet_Icc)
  have hq_eff_eq : ∀ t ∈ TG.J, q_eff t = TG.qScale i j t := fun t ht => by simp [q_eff, ht]
  -- Step 2: Dyadic shell distribution bound \eqref{eq:distfn} for `Q_n = 2^{-n}`.
  let Q_n (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hQn_pos : ∀ n : ℕ, 0 < Q_n n := fun n => by positivity
  let B (n : ℕ) : Set ℝ := J' ∩ {t | Q_n n / 2 < q_eff t ∧ q_eff t ≤ Q_n n}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n =>
    hJ'_meas.inter ((measurableSet_lt measurable_const hq_eff_meas).inter
      (measurableSet_le hq_eff_meas measurable_const))
  have hB_sub_J' : ∀ n, B n ⊆ J' := fun n => Set.inter_subset_left
  have hB_sub_J : ∀ n, B n ⊆ TG.J := fun n => (hB_sub_J' n).trans hJ'_sub
  have hB_r_lb : ∀ n : ℕ, ∀ t ∈ B n, c_r / (TG.N * Q_n n ^ 2) ≤ r_eff t := by
    intro n t ht
    have htJ : t ∈ TG.J := hB_sub_J n ht
    rw [hr_eff_eq t htJ]
    have hqt_le : TG.qScale i j t ≤ Q_n n := by simpa [hq_eff_eq t htJ] using ht.2.2
    by_cases hq1 : TG.qScale i j t = 1
    · have hQn1 : 1 ≤ Q_n n := hq1 ▸ hqt_le
      have hr1 := hgm_r i j hsim t htJ
      have hr_lb : (C_gm * TG.N)⁻¹ ≤ TG.r i j t := by
        have h1 := inv_anti₀ (inv_pos.mpr (mul_pos TG.hN (hr_pos_J t htJ))) hr1
        rw [inv_inv] at h1
        calc (C_gm * TG.N)⁻¹ = C_gm⁻¹ * TG.N⁻¹ := mul_inv _ _
          _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr TG.hN.le)
          _ = TG.r i j t := by field_simp [ne_of_gt TG.hN]
      have hcr : c_r ≤ C_gm⁻¹ := min_le_right _ _
      have hQ2 : 1 ≤ Q_n n ^ 2 := by nlinarith
      calc c_r / (TG.N * Q_n n ^ 2) ≤ C_gm⁻¹ / (TG.N * 1) := by
            refine div_le_div₀ (inv_nonneg.mpr hC_gm_pos.le) hcr (mul_pos TG.hN one_pos)
              (mul_le_mul_of_nonneg_left hQ2 TG.hN.le)
        _ = (C_gm * TG.N)⁻¹ := by field_simp [ne_of_gt hC_gm_pos, ne_of_gt TG.hN]
        _ ≤ TG.r i j t := hr_lb
    · have hq_lt1 : TG.qScale i j t < 1 := lt_of_le_of_ne (TG.qScale_le_one i j t) hq1
      have hq_eq : TG.qScale i j t =
          TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ :=
        min_eq_right (by
          by_contra hgt; push Not at hgt
          have : TG.qScale i j t = 1 := min_eq_left hgt.le
          exact hq1 this)
      have hsqrt_le : (Real.sqrt (TG.N * TG.r i j t))⁻¹ ≤ Q_n n := by
        have h1 : 0 ≤ TG.r i j t := (hr_pos_J t htJ).le
        have h2 : 0 ≤ ‖TG.vRel i j t‖ := norm_nonneg _
        linarith
      have hsq : (TG.N * TG.r i j t)⁻¹ ≤ Q_n n ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hsqrt_le 2
        rwa [inv_pow, Real.sq_sqrt (mul_pos TG.hN (hr_pos_J t htJ)).le] at h1
      have hrlb : (TG.N * Q_n n ^ 2)⁻¹ ≤ TG.r i j t := by
        have h1 := inv_anti₀ (inv_pos.mpr (mul_pos TG.hN (hr_pos_J t htJ))) hsq
        rw [inv_inv] at h1
        calc (TG.N * Q_n n ^ 2)⁻¹ = (Q_n n ^ 2)⁻¹ * TG.N⁻¹ := by rw [mul_inv, mul_comm]
          _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr TG.hN.le)
          _ = TG.r i j t := by field_simp [ne_of_gt TG.hN]
      have hcr1 : c_r ≤ 1 := min_le_left _ _
      have hN_pos : 0 < TG.N := TG.hN
      calc c_r / (TG.N * Q_n n ^ 2) ≤ 1 / (TG.N * Q_n n ^ 2) :=
            div_le_div_of_nonneg_right hcr1 (by positivity)
        _ = (TG.N * Q_n n ^ 2)⁻¹ := one_div _
        _ ≤ TG.r i j t := hrlb
  have hB_dist : ∀ n : ℕ, ∀ p : ℝ, 0 < p →
      volume (B n ∩ {t | r_eff t ≤ p}) ≤ ENNReal.ofReal (C_dist * p / Q_n n) := by
    intro n p hp
    by_cases hp_big : Q_n n / 6 ≤ p
    · have h1 : volume (B n ∩ {t | r_eff t ≤ p}) ≤ volume TG.J :=
        measure_mono (Set.inter_subset_left.trans (hB_sub_J n))
      have h2 : volume TG.J ≤ ENNReal.ofReal 1 := by
        change volume (Icc TG.t₀ TG.t₁) ≤ ENNReal.ofReal 1
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal TG.len_le_one
      have h3 : (1 : ℝ) ≤ C_dist * p / Q_n n := by
        rw [one_le_div (hQn_pos n)]
        have hcd6 : 6 ≤ C_dist := le_max_left _ _
        nlinarith
      exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal h3))
    · push Not at hp_big
      by_cases hne : (B n ∩ {t | r_eff t ≤ p}).Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact bot_le
      rcases hne with ⟨t₀, ht₀B, ht₀p⟩
      have ht₀J : t₀ ∈ TG.J := hB_sub_J n ht₀B
      have hQ_lb : a_occ * TG.N ^ (-(1 / 3 : ℝ)) ≤ Q_n n / 6 := by
        have h1 : TG.N ^ (-(1 / 3 : ℝ)) ≤ Q_n n :=
          (TG.qScale_ge_N_neg_third hsim ht₀J).trans (by simpa [hq_eff_eq t₀ ht₀J] using ht₀B.2.2)
        have ha1 : a_occ ≤ 1 / 6 := min_le_left _ _
        calc a_occ * TG.N ^ (-(1 / 3 : ℝ)) ≤ (1 / 6 : ℝ) * Q_n n :=
              mul_le_mul ha1 h1 (Real.rpow_nonneg TG.hN.le _) (by norm_num)
          _ = Q_n n / 6 := by ring
      have hp_lb : a_occ / (TG.N * (Q_n n / 6) ^ 2) ≤ p := by
        have h1 : c_r / (TG.N * Q_n n ^ 2) ≤ p := (hB_r_lb n t₀ ht₀B).trans ht₀p
        have ha2 : a_occ ≤ c_r / 36 := min_le_right _ _
        have hN_pos : 0 < TG.N := TG.hN
        calc a_occ / (TG.N * (Q_n n / 6) ^ 2)
            ≤ (c_r / 36) / (TG.N * (Q_n n / 6) ^ 2) :=
              div_le_div_of_nonneg_right ha2 (by positivity)
          _ = c_r / (TG.N * Q_n n ^ 2) := by
              field_simp [ne_of_gt TG.hN, ne_of_gt (hQn_pos n)]; norm_num
          _ ≤ p := h1
      have hsub_visit : B n ∩ {t | r_eff t ≤ p} ⊆ TG.visitSet p (Q_n n / 6) i j := by
        intro t ⟨htB, htp⟩
        have htJ : t ∈ TG.J := hB_sub_J n htB
        have hrt_le : TG.r i j t ≤ p := by simpa [hr_eff_eq t htJ] using htp
        have hq_gt : Q_n n / 2 < TG.qScale i j t := by simpa [hq_eff_eq t htJ] using htB.2.1
        have hq_le_sum : TG.qScale i j t ≤
            TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ := min_le_right _ _
        refine ⟨htJ, hrt_le, ?_⟩
        by_cases hv : Q_n n / 6 ≤ ‖TG.v i t - TG.v j t‖
        · exact Or.inl hv
        · right
          refine ⟨hsim, ?_⟩
          have hsqrt_ge : Q_n n / 6 ≤ (Real.sqrt (TG.N * TG.r i j t))⁻¹ := by
            unfold vRel at hq_le_sum; linarith
          have hsq : (Q_n n / 6) ^ 2 ≤ (TG.N * TG.r i j t)⁻¹ := by
            have h1 := pow_le_pow_left₀ (by positivity) hsqrt_ge 2
            rwa [inv_pow, Real.sq_sqrt (mul_pos TG.hN (hr_pos_J t htJ)).le] at h1
          have h1 := mul_le_mul_of_nonneg_left hsq (mul_pos TG.hN (hr_pos_J t htJ)).le
          rw [mul_inv_cancel₀ (ne_of_gt (mul_pos TG.hN (hr_pos_J t htJ)))] at h1
          have : TG.N * (Q_n n / 6) ^ 2 * ‖TG.x i t - TG.x j t‖ =
              TG.N * TG.r i j t * (Q_n n / 6) ^ 2 := by unfold GroupSystem.r; ring
          linarith
      have hcov := hC_occ k hk TG.toGroupSystem p (Q_n n / 6) hL₀_eq TG.len_le_one hQ_lb hp_lb
        (fun l t ht => by rw [← hG_eq]; exact TG.hg_bound l t ht)
        (fun l => by simp [TG.hB_zero]) i j hsim.2
      rcases hcov with ⟨m, iv, hm, hlen_iv, hsub_iv⟩
      have hvol_cov : volume (B n ∩ {t | r_eff t ≤ p}) ≤
          ∑ r : Fin m, volume (Icc (iv r).1 (iv r).2) := by
        calc volume (B n ∩ {t | r_eff t ≤ p})
            ≤ volume (⋃ r : Fin m, Icc (iv r).1 (iv r).2) := measure_mono (hsub_visit.trans hsub_iv)
          _ ≤ ∑ r : Fin m, volume (Icc (iv r).1 (iv r).2) := measure_iUnion_fintype_le volume _
      have hterm_vol : ∀ r : Fin m, volume (Icc (iv r).1 (iv r).2) ≤ ENNReal.ofReal (6 * p / Q_n n) := by
        intro r
        rw [Real.volume_Icc]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (hlen_iv r).2
        have hcalc : p / (Q_n n / 6) = 6 * p / Q_n n := by field_simp [ne_of_gt (hQn_pos n)]
        linarith
      calc volume (B n ∩ {t | r_eff t ≤ p})
          ≤ ∑ _r : Fin m, ENNReal.ofReal (6 * p / Q_n n) := hvol_cov.trans (Finset.sum_le_sum fun r _ => hterm_vol r)
        _ = (m : ℝ≥0∞) * ENNReal.ofReal (6 * p / Q_n n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (C_dist * p / Q_n n) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hm_le : (m : ℝ) ≤ C_occ := by exact_mod_cast hm
            have hcd : 6 * (C_occ : ℝ) ≤ C_dist := le_max_right _ _
            have hcalc : (m : ℝ) * (6 * p / Q_n n) = (6 * (m : ℝ)) * p / Q_n n := by ring
            rw [hcalc]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp.le) (hQn_pos n).le
  -- Integrability of `r⁻²`, `r⁻³`, and `W` integrand on `J'` (all continuous on compact `J`).
  have hr2_int : IntegrableOn (fun t => (TG.r i j t ^ 2)⁻¹) J' volume := by
    have hc : ContinuousOn (fun t => (TG.r i j t ^ 2)⁻¹) TG.J :=
      (hr_cont.pow 2).inv₀ fun t ht => pow_ne_zero 2 (ne_of_gt (hr_pos_J t ht))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set hJ'_sub
  have hr3_int : IntegrableOn (fun t => (TG.r i j t ^ 3)⁻¹) J' volume := by
    have hc : ContinuousOn (fun t => (TG.r i j t ^ 3)⁻¹) TG.J :=
      (hr_cont.pow 3).inv₀ fun t ht => pow_ne_zero 3 (ne_of_gt (hr_pos_J t ht))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set hJ'_sub
  have hW_int : IntegrableOn
      (fun t => (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) J' volume := by
    have hc : ContinuousOn
        (fun t => (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) TG.J := by
      refine ContinuousOn.div ?_ ((hr_cont.pow 3).mul hq_cont) ?_
      · exact (continuousOn_const.add ((hq_cont.log fun t ht => ne_of_gt (hq_pos_J t ht)).abs)).pow 2
      · intro t ht; exact ne_of_gt (mul_pos (pow_pos (hr_pos_J t ht) 3) (hq_pos_J t ht))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set hJ'_sub
  -- Partition `J'` into disjoint shells `B n`.
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro t htm htn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : Q_n n ≤ Q_n m / 2 := by
        unfold Q_n
        have h1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)) h1
        rw [pow_succ, mul_inv] at h2
        linarith
      linarith [htm.2.1, htn.2.2]
    · have hle : Q_n m ≤ Q_n n / 2 := by
        unfold Q_n
        have h1 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
        have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1)) h1
        rw [pow_succ, mul_inv] at h2
        linarith
      linarith [htn.2.1, htm.2.2]
  have hB_union : ⋃ n : ℕ, B n = J' := by
    ext t
    simp only [mem_iUnion, B, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨_, htJ', _⟩; exact htJ'
    · intro htJ'
      have htJ := hJ'_sub htJ'
      have hqt_pos : 0 < q_eff t := by rw [hq_eff_eq t htJ]; exact hq_pos_J t htJ
      have hqt_le1 : q_eff t ≤ 1 := by rw [hq_eff_eq t htJ]; exact TG.qScale_le_one i j t
      have hinv_ge1 : 1 ≤ (q_eff t)⁻¹ := one_le_inv₀ hqt_pos |>.mpr hqt_le1
      let n : ℕ := Nat.floor (Real.logb 2 (q_eff t)⁻¹)
      have hlog_nn : 0 ≤ Real.logb 2 (q_eff t)⁻¹ := Real.logb_nonneg (by norm_num) hinv_ge1
      have h1 : (2 : ℝ) ^ n ≤ (q_eff t)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le hlog_nn)
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hqt_pos)] at h
        exact h
      have h2 : (q_eff t)⁻¹ < (2 : ℝ) ^ (n + 1) := by
        have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (Nat.lt_floor_add_one (Real.logb 2 (q_eff t)⁻¹))
        rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hqt_pos)] at h
        have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [show (Nat.floor (Real.logb 2 (q_eff t)⁻¹) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) from hcast,
          Real.rpow_natCast] at h
        exact h
      refine ⟨n, htJ', ?_, ?_⟩
      · have h3 := inv_strictAnti₀ (inv_pos.mpr hqt_pos) h2
        rw [inv_inv, pow_succ, mul_inv] at h3
        unfold Q_n; linarith
      · have h3 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) h1
        rwa [inv_inv] at h3
  -- Shell-wise bounds on `I(B n)`: `I(B n) ≤ C_1 * Q_n n` and `I(B n) ≤ C_2 * √(D(B n) / (N * Q_n n))`.
  have hI_nonneg : ∀ n, 0 ≤ TG.I_int i j (B n) := fun n =>
    mul_nonneg (inv_nonneg.mpr TG.hN.le) (setIntegral_nonneg (hB_meas n) fun t _ => by positivity)
  have hD_nonneg : ∀ n, 0 ≤ TG.D_int i j (B n) := fun n =>
    mul_nonneg (inv_nonneg.mpr TG.hN.le)
      (setIntegral_nonneg (hB_meas n) fun t _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
  have hIB_bound1 : ∀ n : ℕ, TG.I_int i j (B n) ≤ C_1 * Q_n n := by
    intro n
    have hr2_Bn : IntegrableOn (fun t => (TG.r i j t ^ 2)⁻¹) (B n) volume :=
      hr2_int.mono_set (hB_sub_J' n)
    have h1 : ENNReal.ofReal (∫ t in B n, (TG.r i j t ^ 2)⁻¹) =
        ∫⁻ t in B n, ENNReal.ofReal ((r_eff t ^ 2)⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal hr2_Bn (Filter.Eventually.of_forall fun _ => by positivity)]
      exact setLIntegral_congr_fun (hB_meas n) fun t ht => by rw [hr_eff_eq t (hB_sub_J n ht)]
    have h2 : B n = B n ∩ {t | c_r / (TG.N * Q_n n ^ 2) ≤ r_eff t} := by
      ext t; simp only [mem_inter_iff, mem_setOf_eq, iff_self_and]
      exact hB_r_lb n t
    have hQn_n_pos : 0 < Q_n n := hQn_pos n
    have hpow := ordered_impulse_lintegral_pow (hB_meas n) hr_eff_meas
      (fun t ht => hr_eff_pos t (hB_sub_J' n ht)) hC_dist_pos.le hQn_n_pos
      (hB_dist n) (d := c_r / (TG.N * Q_n n ^ 2)) (by positivity) (ν := 2) le_rfl
    rw [← h2, ← h1] at hpow
    have hreal : ∫ t in B n, (TG.r i j t ^ 2)⁻¹ ≤
        4 * C_dist * ((c_r / (TG.N * Q_n n ^ 2)) ^ 1)⁻¹ / Q_n n :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
    unfold I_int
    have hcalc : TG.N⁻¹ * (4 * C_dist * ((c_r / (TG.N * Q_n n ^ 2)) ^ 1)⁻¹ / Q_n n) =
        C_1 * Q_n n := by
      unfold C_1; simp only [pow_one]
      field_simp [ne_of_gt TG.hN, ne_of_gt hc_r_pos, ne_of_gt hQn_n_pos]
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr TG.hN.le)
  have hIB_bound2 : ∀ n : ℕ, (TG.I_int i j (B n)) ^ 2 ≤
      (8 * C_dist) * (TG.D_int i j (B n) / (TG.N * Q_n n)) := by
    intro n
    have hQn_n_pos : 0 < Q_n n := hQn_pos n
    have hr2_Bn : IntegrableOn (fun t => (TG.r i j t ^ 2)⁻¹) (B n) volume :=
      hr2_int.mono_set (hB_sub_J' n)
    have hr3_Bn : IntegrableOn (fun t => (TG.r i j t ^ 3)⁻¹) (B n) volume :=
      hr3_int.mono_set (hB_sub_J' n)
    have h1 : ENNReal.ofReal (∫ t in B n, (TG.r i j t ^ 2)⁻¹) =
        ∫⁻ t in B n, ENNReal.ofReal ((r_eff t ^ 2)⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal hr2_Bn (Filter.Eventually.of_forall fun _ => by positivity)]
      exact setLIntegral_congr_fun (hB_meas n) fun t ht => by rw [hr_eff_eq t (hB_sub_J n ht)]
    have h2 : ENNReal.ofReal (∫ t in B n, (TG.r i j t ^ 3)⁻¹) =
        ∫⁻ t in B n, ENNReal.ofReal ((r_eff t ^ 3)⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal hr3_Bn
        (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))]
      exact setLIntegral_congr_fun (hB_meas n) fun t ht => by rw [hr_eff_eq t (hB_sub_J n ht)]
    have hsq := ordered_impulse_lintegral_sq (hB_meas n) hr_eff_meas
      (fun t ht => hr_eff_pos t (hB_sub_J' n ht)) hC_dist_pos.le hQn_n_pos (hB_dist n)
    rw [← h1, ← h2, ← ENNReal.ofReal_pow (setIntegral_nonneg (hB_meas n) fun _ _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hsq
    have hreal : (∫ t in B n, (TG.r i j t ^ 2)⁻¹) ^ 2 ≤
        (8 * C_dist / Q_n n) * ∫ t in B n, (TG.r i j t ^ 3)⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by positivity)
          (setIntegral_nonneg (hB_meas n) fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)))).mp hsq
    unfold I_int D_int
    rw [mul_pow]
    have hcalc : (TG.N⁻¹) ^ 2 * ((8 * C_dist / Q_n n) * ∫ t in B n, (TG.r i j t ^ 3)⁻¹) =
        8 * C_dist * (TG.N⁻¹ * (∫ t in B n, (TG.r i j t ^ 3)⁻¹) / (TG.N * Q_n n)) := by
      field_simp [ne_of_gt TG.hN, ne_of_gt hQn_n_pos]
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hreal (sq_nonneg _)
  -- Sum of `I(B n)` equals `I(J')`.
  have hI_tsum : HasSum (fun n => TG.I_int i j (B n)) (TG.I_int i j J') := by
    have h1 := hasSum_integral_iUnion hB_meas hB_disj
      (by rwa [hB_union] : IntegrableOn (fun t => (TG.r i j t ^ 2)⁻¹) (⋃ n, B n) volume)
    rw [hB_union] at h1
    exact h1.mul_left TG.N⁻¹
  have hW_tsum : HasSum (fun n => TG.W_int i j (B n)) (TG.W_int i j J') := by
    have h1 := hasSum_integral_iUnion hB_meas hB_disj
      (by rwa [hB_union] : IntegrableOn
        (fun t => (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t))
        (⋃ n, B n) volume)
    rw [hB_union] at h1
    exact h1.mul_left TG.N⁻¹
  refine ⟨?_, ?_⟩
  swap
  · intro U hU hqU
    have hC₁ : 0 ≤ C_1 := by dsimp [C_1]; positivity
    have hCtot : 4 * C_1 ≤ C_tot :=
      (le_max_right ..).trans ((le_max_right ..).trans
        ((le_max_right ..).trans (le_max_right ..)))
    by_cases hex : ∃ n, (B n).Nonempty
    · let n₀ := Nat.find hex
      obtain ⟨t, ht⟩ := Nat.find_spec hex
      have htJ := hB_sub_J' n₀ ht
      have hqt : Q_n n₀ / 2 < TG.qScale i j t := by
        have h : Q_n n₀ / 2 < q_eff t := ht.2.1
        rwa [hq_eff_eq t (hJ'_sub htJ)] at h
      have hQ₀ : Q_n n₀ ≤ 2 * U := by linarith only [hqt, hqU t htJ]
      have hzero (n : ℕ) (hn : n < n₀) : TG.I_int i j (B n) = 0 := by
        have h := Set.not_nonempty_iff_eq_empty.mp (Nat.find_min hex hn)
        simp [h, I_int]
      have hle (m : ℕ) : TG.I_int i j (B (n₀ + m)) ≤
          (C_1 * Q_n n₀) * ((1 : ℝ) / 2) ^ m := by
        have h := hIB_bound1 (n₀ + m)
        simpa only [Q_n, pow_add, mul_inv, ← inv_pow, one_div, mul_assoc] using h
      have hpartial (M : ℕ) : (∑ n ∈ Finset.range M, TG.I_int i j (B n)) ≤ 4 * C_1 * U := by
        calc
          _ = ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < n₀), TG.I_int i j (B n) := by
            symm
            apply Finset.sum_filter_of_ne
            intro n _ hn
            exact fun hn' => hn (hzero n (by simpa using hn'))
          _ ≤ ∑ n ∈ (Finset.range M).image (fun m => n₀ + m), TG.I_int i j (B n) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hI_nonneg n)
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hn
            refine Finset.mem_image.mpr ⟨n - n₀, ?_, by omega⟩
            rw [Finset.mem_range]
            omega
          _ = ∑ m ∈ Finset.range M, TG.I_int i j (B (n₀ + m)) :=
            Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h
          _ ≤ ∑ m ∈ Finset.range M, (C_1 * Q_n n₀) * ((1 : ℝ) / 2) ^ m :=
            Finset.sum_le_sum fun m _ => hle m
          _ ≤ (C_1 * Q_n n₀) * 2 := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₁ (hQn_pos _).le)
            have h := summable_geometric_two.sum_le_tsum (Finset.range M) (fun m _ => by positivity)
            rwa [tsum_geometric_two] at h
          _ ≤ 4 * C_1 * U := by
            nlinarith only [mul_le_mul_of_nonneg_left hQ₀ hC₁]
      exact (le_of_tendsto hI_tsum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)).trans
        (mul_le_mul_of_nonneg_right hCtot hU)
    · have hzero (n : ℕ) : TG.I_int i j (B n) = 0 := by
        have h := Set.not_nonempty_iff_eq_empty.mp (fun hn => hex ⟨n, hn⟩)
        simp [h, I_int]
      have h := hI_tsum.tsum_eq
      simp only [hzero, tsum_zero] at h
      rw [← h]
      exact mul_nonneg hC_tot_pos.le hU
  -- Prove both inequalities in \eqref{eq:impulse}.
  constructor
  · -- First inequality: `I(J')² ≤ C_tot * W(J') / N`.
    have hshell_W : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * (TG.D_int i j (B n) / Q_n n) ≤
        (Real.log 2)⁻¹ ^ 2 * TG.W_int i j (B n) := by
      intro n
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      have hpt : ∀ t ∈ B n,
          ((n : ℝ) + 1) ^ 2 * (Q_n n)⁻¹ * (TG.r i j t ^ 3)⁻¹ ≤
          (Real.log 2)⁻¹ ^ 2 * ((1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) := by
        intro t ht
        have htJ := hB_sub_J n ht
        have hqt_pos := hq_pos_J t htJ
        have hqt_le : TG.qScale i j t ≤ Q_n n := by simpa [hq_eff_eq t htJ] using ht.2.2
        have hlog_ge : (n : ℝ) * Real.log 2 ≤ |Real.log (TG.qScale i j t)| := by
          have h1 : Real.log (TG.qScale i j t) ≤ Real.log (Q_n n) :=
            Real.log_le_log hqt_pos hqt_le
          have h2 : Real.log (Q_n n) = -((n : ℝ) * Real.log 2) := by
            unfold Q_n; rw [Real.log_inv, Real.log_pow]
          have h3 : Real.log (TG.qScale i j t) ≤ 0 :=
            Real.log_nonpos hqt_pos.le (TG.qScale_le_one i j t)
          rw [abs_of_nonpos h3]; linarith
        have h1log : Real.log 2 * ((n : ℝ) + 1) ≤ 1 + |Real.log (TG.qScale i j t)| := by linarith
        have hsq_log : (Real.log 2) ^ 2 * ((n : ℝ) + 1) ^ 2 ≤ (1 + |Real.log (TG.qScale i j t)|) ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) h1log 2
          rwa [mul_pow] at h
        have hq_inv : (Q_n n)⁻¹ ≤ (TG.qScale i j t)⁻¹ := inv_anti₀ hqt_pos hqt_le
        have hcomb : ((n : ℝ) + 1) ^ 2 * (Q_n n)⁻¹ ≤
            (Real.log 2)⁻¹ ^ 2 * ((1 + |Real.log (TG.qScale i j t)|) ^ 2 * (TG.qScale i j t)⁻¹) := by
          have h1 : ((n : ℝ) + 1) ^ 2 ≤ (Real.log 2)⁻¹ ^ 2 * (1 + |Real.log (TG.qScale i j t)|) ^ 2 := by
            rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hlog2_pos)]
            linarith
          have h2 := mul_le_mul h1 hq_inv (inv_nonneg.mpr (hQn_pos n).le) (by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_right hcomb (inv_nonneg.mpr (pow_nonneg (hr_pos_J t htJ).le 3))
        have hcalc : (Real.log 2)⁻¹ ^ 2 * ((1 + |Real.log (TG.qScale i j t)|) ^ 2 * (TG.qScale i j t)⁻¹) *
            (TG.r i j t ^ 3)⁻¹ =
            (Real.log 2)⁻¹ ^ 2 * ((1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) := by
          field_simp [ne_of_gt hlog2_pos, ne_of_gt (hr_pos_J t htJ), ne_of_gt hqt_pos]
        rwa [hcalc] at h3
      have hle := setIntegral_mono_on
        ((hr3_int.mono_set (hB_sub_J' n)).const_mul (((n : ℝ) + 1) ^ 2 * (Q_n n)⁻¹))
        ((hW_int.mono_set (hB_sub_J' n)).const_mul ((Real.log 2)⁻¹ ^ 2))
        (hB_meas n) hpt
      rw [integral_const_mul, integral_const_mul] at hle
      unfold D_int W_int
      have hcalc : ((n : ℝ) + 1) ^ 2 * (TG.N⁻¹ * (∫ t in B n, (TG.r i j t ^ 3)⁻¹) / Q_n n) =
          TG.N⁻¹ * (((n : ℝ) + 1) ^ 2 * (Q_n n)⁻¹ * ∫ t in B n, (TG.r i j t ^ 3)⁻¹) := by
        field_simp [ne_of_gt TG.hN, ne_of_gt (hQn_pos n)]
      rw [hcalc]
      calc TG.N⁻¹ * (((n : ℝ) + 1) ^ 2 * (Q_n n)⁻¹ * ∫ t in B n, (TG.r i j t ^ 3)⁻¹)
          ≤ TG.N⁻¹ * ((Real.log 2)⁻¹ ^ 2 * ∫ t in B n,
              (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr TG.hN.le)
        _ = (Real.log 2)⁻¹ ^ 2 * (TG.N⁻¹ * ∫ t in B n,
              (1 + |Real.log (TG.qScale i j t)|) ^ 2 / (TG.r i j t ^ 3 * TG.qScale i j t)) := by ring
    -- Cauchy-Schwarz on partial sums `∑_{n < M} I(B n)`, then pass to the limit `M → ∞`.
    have hpartial : ∀ M : ℕ, (∑ n ∈ Finset.range M, TG.I_int i j (B n)) ^ 2 ≤
        C_W * TG.W_int i j J' / TG.N := by
      intro M
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
        (fun n => ((n : ℝ) + 1)⁻¹) (fun n => ((n : ℝ) + 1) * TG.I_int i j (B n))
      have hcancel : ∑ n ∈ Finset.range M, ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * TG.I_int i j (B n)) =
          ∑ n ∈ Finset.range M, TG.I_int i j (B n) :=
        Finset.sum_congr rfl fun n _ => by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]
      rw [hcancel] at hcs
      have hsum_inv_sq : ∑ n ∈ Finset.range M, (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 2 := by
        -- Elementary telescoping bound: `1/(n+1)² ≤ 1/(n(n+1)) = 1/n - 1/(n+1)` for `n ≥ 1`.
        induction M with
        | zero => simp
        | succ M ih =>
          cases M with
          | zero => norm_num
          | succ M =>
            have htele : ∀ K : ℕ, ∑ n ∈ Finset.range (K + 1), (((n : ℝ) + 1)⁻¹) ^ 2 ≤
                2 - ((K : ℝ) + 1)⁻¹ := by
              intro K
              induction K with
              | zero => norm_num
              | succ K ihK =>
                rw [Finset.sum_range_succ]
                have hstep : ((((K + 1 : ℕ) : ℝ) + 1)⁻¹) ^ 2 ≤
                    ((K : ℝ) + 1)⁻¹ - (((K + 1 : ℕ) : ℝ) + 1)⁻¹ := by
                  push_cast
                  have h1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
                  have h2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
                  rw [inv_pow]
                  have : ((K : ℝ) + 1)⁻¹ - ((K : ℝ) + 1 + 1)⁻¹ =
                      1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
                    field_simp [ne_of_gt h1, ne_of_gt h2]; ring
                  rw [this, one_div]
                  exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)
                linarith
            have h1 := htele (M + 1)
            have h2 : (0 : ℝ) ≤ (((M + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
            linarith
      have hsum_IB2 : ∑ n ∈ Finset.range M, (((n : ℝ) + 1) * TG.I_int i j (B n)) ^ 2 ≤
          (8 * C_dist / (Real.log 2) ^ 2) * TG.W_int i j J' / TG.N := by
        have hterm : ∀ n : ℕ, (((n : ℝ) + 1) * TG.I_int i j (B n)) ^ 2 ≤
            (8 * C_dist / (Real.log 2) ^ 2 / TG.N) * TG.W_int i j (B n) := by
          intro n
          rw [mul_pow]
          have h1 := mul_le_mul_of_nonneg_left (hIB_bound2 n) (sq_nonneg ((n : ℝ) + 1))
          have h2 := hshell_W n
          have hcalc1 : ((n : ℝ) + 1) ^ 2 * (8 * C_dist * (TG.D_int i j (B n) / (TG.N * Q_n n))) =
              (8 * C_dist / TG.N) * (((n : ℝ) + 1) ^ 2 * (TG.D_int i j (B n) / Q_n n)) := by
            field_simp [ne_of_gt TG.hN, ne_of_gt (hQn_pos n)]
          have hcalc2 : (8 * C_dist / TG.N) * ((Real.log 2)⁻¹ ^ 2 * TG.W_int i j (B n)) =
              (8 * C_dist / (Real.log 2) ^ 2 / TG.N) * TG.W_int i j (B n) := by
            rw [inv_pow]; ring
          rw [hcalc1] at h1
          exact h1.trans (hcalc2 ▸ mul_le_mul_of_nonneg_left h2 (by positivity))
        have hW_nn : ∀ n, 0 ≤ TG.W_int i j (B n) := fun n =>
          mul_nonneg (inv_nonneg.mpr TG.hN.le)
            (setIntegral_nonneg (hB_meas n) fun t ht =>
              div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hr_pos_J t (hB_sub_J n ht)).le 3)
                (hq_pos_J t (hB_sub_J n ht)).le))
        calc ∑ n ∈ Finset.range M, (((n : ℝ) + 1) * TG.I_int i j (B n)) ^ 2
            ≤ ∑ n ∈ Finset.range M, (8 * C_dist / (Real.log 2) ^ 2 / TG.N) * TG.W_int i j (B n) :=
              Finset.sum_le_sum fun n _ => hterm n
          _ = (8 * C_dist / (Real.log 2) ^ 2 / TG.N) * ∑ n ∈ Finset.range M, TG.W_int i j (B n) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (8 * C_dist / (Real.log 2) ^ 2 / TG.N) * TG.W_int i j J' :=
              mul_le_mul_of_nonneg_left
                (sum_le_hasSum (Finset.range M) (fun n _ => hW_nn n) hW_tsum) (by positivity)
          _ = (8 * C_dist / (Real.log 2) ^ 2) * TG.W_int i j J' / TG.N := by ring
      have hprod := mul_le_mul hsum_inv_sq hsum_IB2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      have hcalc : 2 * ((8 * C_dist / (Real.log 2) ^ 2) * TG.W_int i j J' / TG.N) =
          C_W * TG.W_int i j J' / TG.N := by unfold C_W; ring
      exact hcs.trans (hcalc ▸ hprod)
    have htend : Filter.Tendsto (fun M => (∑ n ∈ Finset.range M, TG.I_int i j (B n)) ^ 2)
        Filter.atTop (nhds ((TG.I_int i j J') ^ 2)) :=
      (hI_tsum.tendsto_sum_nat).pow 2
    have hlim : (TG.I_int i j J') ^ 2 ≤ C_W * TG.W_int i j J' / TG.N :=
      le_of_tendsto htend (Filter.Eventually.of_forall hpartial)
    have hCW_le : C_W ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
    have hW_nn : 0 ≤ TG.W_int i j J' :=
      mul_nonneg (inv_nonneg.mpr TG.hN.le)
        (setIntegral_nonneg hJ'_meas fun t ht =>
          div_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hr_pos_J t (hJ'_sub ht)).le 3)
            (hq_pos_J t (hJ'_sub ht)).le))
    exact hlim.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCW_le hW_nn) TG.hN.le)
  · -- Second inequality: `I(J') ≤ C_tot * (D(J') / N)^(1/3)`.
    have hD_nn : 0 ≤ TG.D_int i j J' :=
      mul_nonneg (inv_nonneg.mpr TG.hN.le)
        (setIntegral_nonneg hJ'_meas fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
    by_cases hD0 : TG.D_int i j J' = 0
    · -- If `D(J') = 0`, then every `D(B n) = 0`, so every `I(B n) = 0`, hence `I(J') = 0`.
      have hIB0 : ∀ n, TG.I_int i j (B n) = 0 := by
        intro n
        have hDB_le : TG.D_int i j (B n) ≤ TG.D_int i j J' := by
          unfold D_int
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr TG.hN.le)
          exact setIntegral_mono_set hr3_int
            (ae_restrict_of_forall_mem hJ'_meas fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
            (Filter.Eventually.of_forall (hB_sub_J' n))
        have hDB0 : TG.D_int i j (B n) = 0 := le_antisymm (hD0 ▸ hDB_le) (hD_nonneg n)
        have hsq := hIB_bound2 n
        rw [hDB0, zero_div, mul_zero] at hsq
        nlinarith [sq_nonneg (TG.I_int i j (B n)), hI_nonneg n]
      have hI0 : TG.I_int i j J' = 0 := by
        have h := hI_tsum.tsum_eq
        simp [hIB0] at h
        exact h.symm
      rw [hI0, hD0, zero_div]
      positivity
    · have hD_pos : 0 < TG.D_int i j J' := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      let Qs : ℝ := (TG.D_int i j J' / TG.N) ^ ((1 : ℝ) / 3)
      have hQs_pos : 0 < Qs := Real.rpow_pos_of_pos (div_pos hD_pos TG.hN) _
      have hQs3 : Qs ^ 3 = TG.D_int i j J' / TG.N := by
        unfold Qs
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hD_pos TG.hN).le]
        norm_num
      have hIB_sqrt : ∀ n : ℕ, TG.I_int i j (B n) ≤ C_2 * Real.sqrt (Qs ^ 3 / Q_n n) := by
        intro n
        have hDB_le : TG.D_int i j (B n) ≤ TG.D_int i j J' := by
          unfold D_int
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr TG.hN.le)
          exact setIntegral_mono_set hr3_int
            (ae_restrict_of_forall_mem hJ'_meas fun _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))
            (Filter.Eventually.of_forall (hB_sub_J' n))
        have h1 : (TG.I_int i j (B n)) ^ 2 ≤ (8 * C_dist) * (Qs ^ 3 / Q_n n) := by
          have h := hIB_bound2 n
          have h2 : TG.D_int i j (B n) / (TG.N * Q_n n) ≤ Qs ^ 3 / Q_n n := by
            rw [hQs3, div_div]
            exact div_le_div_of_nonneg_right hDB_le (mul_pos TG.hN (hQn_pos n)).le
          exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h2 : TG.I_int i j (B n) ≤ Real.sqrt ((8 * C_dist) * (Qs ^ 3 / Q_n n)) := by
          rw [← Real.sqrt_sq (hI_nonneg n)]
          exact Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_mul (by positivity)] at h2
      -- Split partial sums `∑_{n < M} I(B n)` at `n₀` (the least `n` with `Q_n n ≤ Qs`).
      let n₀ : ℕ := if 1 ≤ Qs then 0 else Nat.floor (Real.logb 2 Qs⁻¹) + 1
      have hQn0_le : Q_n n₀ ≤ Qs := by
        by_cases h1 : 1 ≤ Qs
        · simp [n₀, Q_n, h1]
        · push Not at h1
          have hinv_gt1 : 1 < Qs⁻¹ := (one_lt_inv₀ hQs_pos).mpr h1
          have hlt : Real.logb 2 Qs⁻¹ < (n₀ : ℝ) := by
            simp only [n₀, if_neg (not_le.mpr h1)]
            exact_mod_cast Nat.lt_floor_add_one (Real.logb 2 Qs⁻¹)
          have hpow : Qs⁻¹ < (2 : ℝ) ^ n₀ := by
            have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
            rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hQs_pos)] at h
            exact h
          have h2 := inv_anti₀ (inv_pos.mpr hQs_pos) hpow.le
          rwa [inv_inv] at h2
      have hQn0_prev : 0 < n₀ → Qs ≤ Q_n (n₀ - 1) := by
        intro hn0_pos
        have h1 : ¬ (1 ≤ Qs) := by
          intro h; simp [n₀, h] at hn0_pos
        push Not at h1
        have hinv_ge1 : 1 ≤ Qs⁻¹ := (one_le_inv₀ hQs_pos).mpr h1.le
        have hlog_nn : 0 ≤ Real.logb 2 Qs⁻¹ := Real.logb_nonneg (by norm_num) hinv_ge1
        have heq : n₀ - 1 = Nat.floor (Real.logb 2 Qs⁻¹) := by
          simp [n₀, not_le.mpr h1]
        rw [heq]
        have hpow : (2 : ℝ) ^ Nat.floor (Real.logb 2 Qs⁻¹) ≤ Qs⁻¹ := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le hlog_nn)
          rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hQs_pos)] at h
          exact h
        have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.floor (Real.logb 2 Qs⁻¹)) hpow
        rwa [inv_inv] at h2
      have hpartial : ∀ M : ℕ, ∑ n ∈ Finset.range M, TG.I_int i j (B n) ≤ C_D * Qs := by
        intro M
        have hsplit : ∑ n ∈ Finset.range M, TG.I_int i j (B n) =
            (∑ n ∈ (Finset.range M).filter (fun n => n < n₀), TG.I_int i j (B n)) +
            (∑ n ∈ (Finset.range M).filter (fun n => ¬ n < n₀), TG.I_int i j (B n)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        -- High `n ≥ n₀` part: `≤ 2 * C_1 * Qs`.
        have hhigh : ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < n₀), TG.I_int i j (B n) ≤
            2 * C_1 * Qs := by
          have hsub : (Finset.range M).filter (fun n => ¬ n < n₀) ⊆
              (Finset.range M).image (fun m => n₀ + m) := by
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hn
            refine Finset.mem_image.mpr ⟨n - n₀, ?_, by omega⟩
            rw [Finset.mem_range]; omega
          calc ∑ n ∈ (Finset.range M).filter (fun n => ¬ n < n₀), TG.I_int i j (B n)
              ≤ ∑ n ∈ (Finset.range M).image (fun m => n₀ + m), TG.I_int i j (B n) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hI_nonneg n
            _ = ∑ m ∈ Finset.range M, TG.I_int i j (B (n₀ + m)) :=
                Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h
            _ ≤ ∑ m ∈ Finset.range M, C_1 * (Q_n n₀ * ((2 : ℝ)⁻¹) ^ m) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have h1 := hIB_bound1 (n₀ + m)
                have h2 : Q_n (n₀ + m) = Q_n n₀ * ((2 : ℝ)⁻¹) ^ m := by
                  unfold Q_n; rw [pow_add, mul_inv, inv_pow]
                rwa [h2] at h1
            _ = C_1 * Q_n n₀ * ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ m := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            _ ≤ C_1 * Qs * 2 := by
                have hgeom : ∑ m ∈ Finset.range M, ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
                  simp_rw [← one_div]
                  have := summable_geometric_two.sum_le_tsum (Finset.range M) (fun m _ => by positivity)
                  rwa [tsum_geometric_two] at this
                have hC1_nn : 0 ≤ C_1 := by positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left hQn0_le hC1_nn) hgeom
                  (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = 2 * C_1 * Qs := by ring
        -- Low `n < n₀` part: `≤ 4 * C_2 * Qs`.
        have hlow : ∑ n ∈ (Finset.range M).filter (fun n => n < n₀), TG.I_int i j (B n) ≤
            4 * C_2 * Qs := by
          by_cases hn0 : n₀ = 0
          · simp [hn0]; positivity
          have hn0_pos : 0 < n₀ := Nat.pos_of_ne_zero hn0
          have hsub : (Finset.range M).filter (fun n => n < n₀) ⊆ Finset.range n₀ := by
            intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
          have hprev := hQn0_prev hn0_pos
          have hstep : ∑ n ∈ Finset.range n₀, Real.sqrt (Qs ^ 3 / Q_n n) ≤ 4 * Qs := by
            have hterm : ∀ n ∈ Finset.range n₀,
                Real.sqrt (Qs ^ 3 / Q_n n) =
                  Real.sqrt (Qs ^ 3 / Q_n (n₀ - 1)) * ((Real.sqrt 2)⁻¹) ^ (n₀ - 1 - n) := by
              intro n hn
              rw [Finset.mem_range] at hn
              have hdiv : Qs ^ 3 / Q_n n = Qs ^ 3 * (2 : ℝ) ^ n := by unfold Q_n; rw [div_inv_eq_mul]
              have hdiv0 : Qs ^ 3 / Q_n (n₀ - 1) = Qs ^ 3 * (2 : ℝ) ^ (n₀ - 1) := by
                unfold Q_n; rw [div_inv_eq_mul]
              rw [hdiv, hdiv0, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), mul_assoc]
              congr 1
              have hpow : (2 : ℝ) ^ (n₀ - 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n₀ - 1 - n) := by
                rw [← pow_add]; congr 1; omega
              have hsqrt_pow : ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm => rw [pow_succ, Real.sqrt_mul (by positivity), ihm, pow_succ]
              rw [hpow, Real.sqrt_mul (by positivity), mul_assoc]
              simp_rw [hsqrt_pow, inv_pow]
              rw [mul_inv_cancel₀ (by positivity), mul_one]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
            have hgeom : ∑ n ∈ Finset.range n₀, ((Real.sqrt 2)⁻¹) ^ (n₀ - 1 - n) ≤ 4 := by
              have hbij : ∑ n ∈ Finset.range n₀, ((Real.sqrt 2)⁻¹) ^ (n₀ - 1 - n) =
                  ∑ m ∈ Finset.range n₀, ((Real.sqrt 2)⁻¹) ^ m := by
                refine Finset.sum_nbij (fun n => n₀ - 1 - n) ?_ ?_ ?_ ?_
                · intro n hn; rw [Finset.mem_range] at hn ⊢; omega
                · intro a ha b hb h; dsimp only at h; rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega
                · intro m hm; rw [Finset.mem_coe, Finset.mem_range] at hm
                  refine ⟨n₀ - 1 - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
                · intro _ _; rfl
              rw [hbij]
              have hlt1 : (Real.sqrt 2)⁻¹ < 1 := by
                rw [inv_lt_one_iff₀]; right
                have : (1 : ℝ) < Real.sqrt 2 := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
                exact this
              have hsum := (summable_geometric_of_lt_one (by positivity) hlt1).sum_le_tsum
                (Finset.range n₀) (fun m _ => by positivity)
              rw [tsum_geometric_of_lt_one (by positivity) hlt1] at hsum
              have hbound4 : (1 - (Real.sqrt 2)⁻¹)⁻¹ ≤ 4 := by
                have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
                  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
                have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
                  calc (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt2
                    _ = 3 / 4 := by norm_num
                have hpos1 : (0 : ℝ) < 1 - (Real.sqrt 2)⁻¹ := by linarith
                calc (1 - (Real.sqrt 2)⁻¹)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
                  _ = 4 := by norm_num
              exact hsum.trans hbound4
            have hbase : Real.sqrt (Qs ^ 3 / Q_n (n₀ - 1)) ≤ Qs := by
              have h1 : Qs ^ 3 / Q_n (n₀ - 1) ≤ Qs ^ 2 := by
                rw [div_le_iff₀ (hQn_pos (n₀ - 1))]
                have : Qs ^ 3 = Qs ^ 2 * Qs := by ring
                rw [this]
                exact mul_le_mul_of_nonneg_left hprev (sq_nonneg Qs)
              calc Real.sqrt (Qs ^ 3 / Q_n (n₀ - 1)) ≤ Real.sqrt (Qs ^ 2) := Real.sqrt_le_sqrt h1
                _ = Qs := Real.sqrt_sq hQs_pos.le
            calc Real.sqrt (Qs ^ 3 / Q_n (n₀ - 1)) * ∑ n ∈ Finset.range n₀, ((Real.sqrt 2)⁻¹) ^ (n₀ - 1 - n)
                ≤ Qs * 4 := mul_le_mul hbase hgeom (Finset.sum_nonneg fun _ _ => by positivity) hQs_pos.le
              _ = 4 * Qs := by ring
          calc ∑ n ∈ (Finset.range M).filter (fun n => n < n₀), TG.I_int i j (B n)
              ≤ ∑ n ∈ Finset.range n₀, TG.I_int i j (B n) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hI_nonneg n
            _ ≤ ∑ n ∈ Finset.range n₀, C_2 * Real.sqrt (Qs ^ 3 / Q_n n) :=
                Finset.sum_le_sum fun n _ => hIB_sqrt n
            _ = C_2 * ∑ n ∈ Finset.range n₀, Real.sqrt (Qs ^ 3 / Q_n n) := (Finset.mul_sum _ _ _).symm
            _ ≤ C_2 * (4 * Qs) := mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = 4 * C_2 * Qs := by ring
        unfold C_D; linarith
      have hlim : TG.I_int i j J' ≤ C_D * Qs :=
        le_of_tendsto hI_tsum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)
      have hCD_le : C_D ≤ C_tot := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact hlim.trans (mul_le_mul_of_nonneg_right hCD_le hQs_pos.le)

/-- The original weighted and singular impulse inequalities for callers
that do not need the uniform speed-scale bound. -/
theorem lemma_1_2 (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        -- (1) Uniform a priori bounds \eqref{eq:gm}
        (∀ i, ∀ t ∈ TG.J, ‖TG.x i t‖ + ‖TG.v i t‖ ≤ C) ∧
        (∀ i, ∫ t in TG.t₀..TG.t₁, ‖TG.uDeriv i t‖ ≤ C) ∧
        (∀ i j, TG.sim i j → ∀ t ∈ TG.J, (TG.N * TG.r i j t)⁻¹ ≤ C) ∧
        (∀ i j, TG.sim i j → TG.I_int i j TG.J ≤ C) ∧
        -- (2) Weighted & singular impulse bounds \eqref{eq:impulse}
        (∀ i j, TG.sim i j → ∀ (J' : Set ℝ), MeasurableSet J' → J' ⊆ TG.J →
          (TG.I_int i j J') ^ 2 ≤ C * TG.W_int i j J' / TG.N ∧
          TG.I_int i j J' ≤ C * (TG.D_int i j J' / TG.N) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C, hC, h⟩ := lemma_1_2_with_scale_impulse k_star L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨C, hC, fun k hk TG hL hG hC hE => ?_⟩
  obtain ⟨hx, hu, hr, hI, hw, _⟩ := h k hk TG hL hG hC hE
  exact ⟨hx, hu, hr, hI, hw⟩

/-! ### Shell occupation (`eq:distfn`) exported for present edges -/

set_option maxHeartbeats 800000 in
/-- On a test group, the time spent in a velocity shell `Q/2 < q ≤ Q` with `r ≤ p`
is at most `C p / Q`. This is the distribution bound \eqref{eq:distfn} used for
the second moment of `r q`. -/
theorem shell_volume_bound (k_star : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ k_star →
      ∀ (TG : TestGroup k),
        TG.L₀ = L₀ → TG.G = G → TG.C₀ = C₀ → TG.Emax = Emax →
        ∀ i j, TG.sim i j →
          ∀ Q, 0 < Q → Q ≤ 1 → ∀ p, 0 < p →
            volume {t ∈ TG.J |
                Q / 2 < TG.qScale i j t ∧ TG.qScale i j t ≤ Q ∧ TG.r i j t ≤ p} ≤
              ENNReal.ofReal (C * p / Q) := by
  let C_gm : ℝ := gmConst k_star G C₀ Emax
  have hC_gm_pos : 0 < C_gm := by
    unfold C_gm gmConst
    positivity
  let c_r : ℝ := min 1 (C_gm⁻¹)
  have hc_r_pos : 0 < c_r := lt_min one_pos (inv_pos.mpr hC_gm_pos)
  let a_occ : ℝ := min (1 / 6 : ℝ) (c_r / 36)
  have ha_occ_pos : 0 < a_occ := lt_min (by norm_num) (by positivity)
  obtain ⟨C_occ, hC_occ⟩ := proposition_1_1 k_star L₀ G 0 a_occ hL₀ hG le_rfl ha_occ_pos
  let C : ℝ := max 6 (6 * (C_occ : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro k hk TG hL₀_eq hG_eq hC₀_eq hEmax_eq i j hsim Q hQ hQ1 p hp
  have hN : 0 < TG.N := TG.hN
  obtain ⟨hgm_xv, _, hgm_r, _⟩ := TG.apriori_bounds hk
  rw [hG_eq, hC₀_eq, hEmax_eq] at hgm_xv hgm_r
  have hr_cont : ContinuousOn (TG.r i j) TG.J := ((TG.hx_cont i).sub (TG.hx_cont j)).norm
  have hr_pos_J : ∀ t ∈ TG.J, 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2
  have hq_cont : ContinuousOn (TG.qScale i j) TG.J := TG.qScale_continuousOn hsim
  classical
  let r_eff : ℝ → ℝ := fun t => if t ∈ TG.J then TG.r i j t else 1
  have hr_eff_meas : Measurable r_eff :=
    hr_cont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hr_eff_eq : ∀ t ∈ TG.J, r_eff t = TG.r i j t := fun t ht => by simp [r_eff, ht]
  let q_eff : ℝ → ℝ := fun t => if t ∈ TG.J then TG.qScale i j t else 1
  have hq_eff_meas : Measurable q_eff :=
    hq_cont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hq_eff_eq : ∀ t ∈ TG.J, q_eff t = TG.qScale i j t := fun t ht => by simp [q_eff, ht]
  let shell : Set ℝ :=
    {t | t ∈ TG.J ∧ Q / 2 < q_eff t ∧ q_eff t ≤ Q ∧ r_eff t ≤ p}
  have hshell_eq :
      shell = {t ∈ TG.J | Q / 2 < TG.qScale i j t ∧ TG.qScale i j t ≤ Q ∧ TG.r i j t ≤ p} := by
    ext t
    constructor
    · rintro ⟨ht, hq1, hq2, hr⟩
      exact ⟨ht, by simpa [hq_eff_eq t ht] using hq1, by simpa [hq_eff_eq t ht] using hq2,
        by simpa [hr_eff_eq t ht] using hr⟩
    · rintro ⟨ht, hq1, hq2, hr⟩
      exact ⟨ht, by simpa [hq_eff_eq t ht] using hq1, by simpa [hq_eff_eq t ht] using hq2,
        by simpa [hr_eff_eq t ht] using hr⟩
  have hshell_meas : MeasurableSet shell :=
    measurableSet_Icc.inter
      ((measurableSet_lt measurable_const hq_eff_meas).inter
        ((measurableSet_le hq_eff_meas measurable_const).inter
          (measurableSet_le hr_eff_meas measurable_const)))
  have hr_lb : ∀ t ∈ shell, c_r / (TG.N * Q ^ 2) ≤ r_eff t := by
    intro t ht
    have htJ : t ∈ TG.J := ht.1
    rw [hr_eff_eq t htJ]
    have hqt_le : TG.qScale i j t ≤ Q := by simpa [hq_eff_eq t htJ] using ht.2.2.1
    by_cases hq1 : TG.qScale i j t = 1
    · have hQ1 : 1 ≤ Q := hq1 ▸ hqt_le
      have hr1 := hgm_r i j hsim t htJ
      have hr_lb' : (C_gm * TG.N)⁻¹ ≤ TG.r i j t := by
        have h1 := inv_anti₀ (inv_pos.mpr (mul_pos hN (hr_pos_J t htJ))) hr1
        rw [inv_inv] at h1
        calc (C_gm * TG.N)⁻¹ = C_gm⁻¹ * TG.N⁻¹ := mul_inv _ _
          _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN.le)
          _ = TG.r i j t := by field_simp [ne_of_gt hN]
      have hcr : c_r ≤ C_gm⁻¹ := min_le_right _ _
      have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
      calc c_r / (TG.N * Q ^ 2) ≤ C_gm⁻¹ / (TG.N * 1) := by
            refine div_le_div₀ (inv_nonneg.mpr hC_gm_pos.le) hcr (mul_pos hN one_pos)
              (mul_le_mul_of_nonneg_left hQ2 hN.le)
        _ = (C_gm * TG.N)⁻¹ := by field_simp [ne_of_gt hC_gm_pos, ne_of_gt hN]
        _ ≤ TG.r i j t := hr_lb'
    · have hq_lt1 : TG.qScale i j t < 1 := lt_of_le_of_ne (TG.qScale_le_one i j t) hq1
      have hq_eq : TG.qScale i j t =
          TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ :=
        min_eq_right (by
          by_contra hgt
          push Not at hgt
          exact hq1 (min_eq_left hgt.le))
      have hsqrt_le : (Real.sqrt (TG.N * TG.r i j t))⁻¹ ≤ Q := by
        have h1 : 0 ≤ TG.r i j t := (hr_pos_J t htJ).le
        have h2 : 0 ≤ ‖TG.vRel i j t‖ := norm_nonneg _
        linarith
      have hsq : (TG.N * TG.r i j t)⁻¹ ≤ Q ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hsqrt_le 2
        rwa [inv_pow, Real.sq_sqrt (mul_pos hN (hr_pos_J t htJ)).le] at h1
      have hrlb : (TG.N * Q ^ 2)⁻¹ ≤ TG.r i j t := by
        have h1 := inv_anti₀ (inv_pos.mpr (mul_pos hN (hr_pos_J t htJ))) hsq
        rw [inv_inv] at h1
        calc (TG.N * Q ^ 2)⁻¹ = (Q ^ 2)⁻¹ * TG.N⁻¹ := by rw [mul_inv, mul_comm]
          _ ≤ (TG.N * TG.r i j t) * TG.N⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hN.le)
          _ = TG.r i j t := by field_simp [ne_of_gt hN]
      have hcr1 : c_r ≤ 1 := min_le_left _ _
      calc c_r / (TG.N * Q ^ 2) ≤ 1 / (TG.N * Q ^ 2) :=
            div_le_div_of_nonneg_right hcr1 (by positivity)
        _ = (TG.N * Q ^ 2)⁻¹ := one_div _
        _ ≤ TG.r i j t := hrlb
  have hvol : volume shell ≤ ENNReal.ofReal (C * p / Q) := by
    by_cases hp_big : Q / 6 ≤ p
    · have h1 : volume shell ≤ volume TG.J := measure_mono (fun t ht => ht.1)
      have h2 : volume TG.J ≤ ENNReal.ofReal 1 := by
        change volume (Icc TG.t₀ TG.t₁) ≤ ENNReal.ofReal 1
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal TG.len_le_one
      have h3 : (1 : ℝ) ≤ C * p / Q := by
        rw [one_le_div hQ]
        have hcd6 : 6 ≤ C := le_max_left _ _
        nlinarith
      exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal h3))
    · push Not at hp_big
      by_cases hne : shell.Nonempty
      swap
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact bot_le
      rcases hne with ⟨t₀, ht₀⟩
      have ht₀J : t₀ ∈ TG.J := ht₀.1
      have hQ_lb : a_occ * TG.N ^ (-(1 / 3 : ℝ)) ≤ Q / 6 := by
        have hq0 : TG.N ^ (-(1 / 3 : ℝ)) ≤ TG.qScale i j t₀ :=
          TG.qScale_ge_N_neg_third hsim ht₀J
        have hq_le : TG.qScale i j t₀ ≤ Q := by simpa [hq_eff_eq t₀ ht₀J] using ht₀.2.2.1
        have hQN : TG.N ^ (-(1 / 3 : ℝ)) ≤ Q := hq0.trans hq_le
        have ha1 : a_occ ≤ 1 / 6 := min_le_left _ _
        calc a_occ * TG.N ^ (-(1 / 3 : ℝ)) ≤ (1 / 6 : ℝ) * Q :=
              mul_le_mul ha1 hQN (Real.rpow_nonneg hN.le _) (by norm_num)
          _ = Q / 6 := by ring
      have hp_lb : a_occ / (TG.N * (Q / 6) ^ 2) ≤ p := by
        have h1 : c_r / (TG.N * Q ^ 2) ≤ p := (hr_lb t₀ ht₀).trans (by
          simpa [hr_eff_eq t₀ ht₀J] using ht₀.2.2.2)
        have ha2 : a_occ ≤ c_r / 36 := min_le_right _ _
        calc a_occ / (TG.N * (Q / 6) ^ 2) ≤ (c_r / 36) / (TG.N * (Q / 6) ^ 2) :=
              div_le_div_of_nonneg_right ha2 (by positivity)
          _ = c_r / (TG.N * Q ^ 2) := by
              field_simp [ne_of_gt hN, ne_of_gt hQ]
              norm_num
          _ ≤ p := h1
      have hsub_visit : shell ⊆ TG.visitSet p (Q / 6) i j := by
        intro t ht
        have htJ : t ∈ TG.J := ht.1
        have hrt_le : TG.r i j t ≤ p := by simpa [hr_eff_eq t htJ] using ht.2.2.2
        have hq_gt : Q / 2 < TG.qScale i j t := by simpa [hq_eff_eq t htJ] using ht.2.1
        refine ⟨htJ, hrt_le, ?_⟩
        by_cases hv : Q / 6 ≤ ‖TG.v i t - TG.v j t‖
        · exact Or.inl hv
        · right
          refine ⟨hsim, ?_⟩
          have hq_le_sum : TG.qScale i j t ≤
              TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ :=
            min_le_right _ _
          have hsqrt_ge : Q / 6 ≤ (Real.sqrt (TG.N * TG.r i j t))⁻¹ := by
            have : Q / 2 <
                TG.r i j t + ‖TG.vRel i j t‖ + (Real.sqrt (TG.N * TG.r i j t))⁻¹ :=
              lt_of_lt_of_le hq_gt hq_le_sum
            unfold vRel at this
            linarith
          have hsq : (Q / 6) ^ 2 ≤ (TG.N * TG.r i j t)⁻¹ := by
            have hpow := pow_le_pow_left₀ (by positivity) hsqrt_ge 2
            rwa [inv_pow, Real.sq_sqrt (mul_pos hN (hr_pos_J t htJ)).le] at hpow
          have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hN (hr_pos_J t htJ)).le
          rw [mul_inv_cancel₀ (ne_of_gt (mul_pos hN (hr_pos_J t htJ)))] at hmul
          have : TG.N * (Q / 6) ^ 2 * ‖TG.x i t - TG.x j t‖ =
              TG.N * TG.r i j t * (Q / 6) ^ 2 := by
            unfold GroupSystem.r
            ring
          linarith
      have hcov := hC_occ k hk TG.toGroupSystem p (Q / 6) hL₀_eq TG.len_le_one hQ_lb hp_lb
        (fun l t ht => by rw [← hG_eq]; exact TG.hg_bound l t ht)
        (fun l => by simp [TG.hB_zero]) i j hsim.2
      rcases hcov with ⟨m, iv, hm, hlen_iv, hsub_iv⟩
      have hvol_cov : volume shell ≤ ∑ r : Fin m, volume (Icc (iv r).1 (iv r).2) := by
        calc volume shell
            ≤ volume (⋃ r : Fin m, Icc (iv r).1 (iv r).2) :=
              measure_mono (hsub_visit.trans hsub_iv)
          _ ≤ ∑ r : Fin m, volume (Icc (iv r).1 (iv r).2) :=
              measure_iUnion_fintype_le volume _
      have hterm_vol : ∀ r : Fin m, volume (Icc (iv r).1 (iv r).2) ≤
          ENNReal.ofReal (6 * p / Q) := by
        intro r
        rw [Real.volume_Icc]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (hlen_iv r).2
        have hcalc : p / (Q / 6) = 6 * p / Q := by field_simp [ne_of_gt hQ]
        linarith
      calc volume shell
          ≤ ∑ _r : Fin m, ENNReal.ofReal (6 * p / Q) :=
            hvol_cov.trans (Finset.sum_le_sum fun r _ => hterm_vol r)
        _ = (m : ℝ≥0∞) * ENNReal.ofReal (6 * p / Q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (C * p / Q) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hm_le : (m : ℝ) ≤ C_occ := by exact_mod_cast hm
            have hcd : 6 * (C_occ : ℝ) ≤ C := le_max_right _ _
            have hcalc : (m : ℝ) * (6 * p / Q) = (6 * (m : ℝ)) * p / Q := by ring
            rw [hcalc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hp.le) hQ.le
  simpa [hshell_eq] using hvol

end TestGroup
end Section1
end CoulombR3

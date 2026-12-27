import Mathlib
import ColdMeanField.Section2.Defs

/-!
# Section 2: Heat Kernel Representation and Coulomb Energy Positivity / `Ḣ⁻¹` Duality

This module proves:
1. The 3D heat kernel `p_t(x) = (4πt)^{-3/2} exp(-|x|²/(4t))` satisfies:
   - `∫ p_t(x) dx = 1`,
   - the semigroup identity `∫ p_a(x - w) p_b(z - w) dw = p_{a+b}(x - z)`,
   - the Coulomb representation `4π ∫₀^∞ p_t(x) dt = |x|⁻¹` for `x ≠ 0`.
2. For finite atom-free measures `μ, ν` on `ℝ³` with finite Coulomb self-energy,
   the signed Coulomb energy `D(μ - ν)` satisfies
   `D(μ - ν) = 4π ∫₀^∞ ∫_{ℝ³} (p_{t/2} * μ(w) - p_{t/2} * ν(w))² dw dt ≥ 0`.
3. Both directions of the sharp `Ḣ⁻¹` duality `D(μ - ν) = 4π ‖μ - ν‖_{Ḣ⁻¹}²`:
   - Upper bound on pairings `|∫ f dμ - ∫ f dν| ≤ (4π)^{-1/2} D(μ - ν)^{1/2} ‖∇f‖_{L²}`
     for compactly supported `C¹` functions and compactly supported Lipschitz functions.
   - Lower bound `D(μ - ν) ≤ 4π A²` for compactly supported `μ, ν` whenever
     `|∫ f dμ - ∫ f dν| ≤ A ‖∇f‖_{L²}` for all `f ∈ C_c¹(ℝ³)`.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory

namespace ColdMeanField

/-! ### Part 1: 1D and 3D Heat Kernels -/

/-- One-dimensional heat kernel `p_t^{(1)}(x) = (4πt)^{-1/2} exp(-x²/(4t))` for `t > 0`. -/
noncomputable def heatKernel1D (t x : ℝ) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t)) else 0

/-- Three-dimensional heat kernel `p_t(x) = (4πt)^{-3/2} exp(-|x|²/(4t))` for `t > 0`. -/
noncomputable def heatKernel (t : ℝ) (x : R3) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)) else 0

lemma heatKernel1D_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel1D t x = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * t)) := by
  unfold heatKernel1D
  simp [ht]

lemma heatKernel_of_pos {t : ℝ} (ht : 0 < t) (x : R3) :
    heatKernel t x = (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  unfold heatKernel
  simp [ht]

lemma heatKernel1D_nonneg (t x : ℝ) : 0 ≤ heatKernel1D t x := by
  unfold heatKernel1D
  split_ifs with ht
  · positivity
  · exact le_rfl

lemma heatKernel_nonneg (t : ℝ) (x : R3) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  split_ifs with ht
  · positivity
  · exact le_rfl

lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x : R3) : 0 < heatKernel t x := by
  rw [heatKernel_of_pos ht]
  positivity

lemma heatKernel_neg (t : ℝ) (x : R3) : heatKernel t (-x) = heatKernel t x := by
  unfold heatKernel
  simp [norm_neg]

lemma heatKernel_sub_comm (t : ℝ) (x z : R3) : heatKernel t (x - z) = heatKernel t (z - x) := by
  rw [← neg_sub, heatKernel_neg]

lemma heatKernel_eq_prod {t : ℝ} (ht : 0 < t) (x : R3) :
    heatKernel t x = ∏ i : Fin 3, heatKernel1D t (x i) := by
  rw [heatKernel_of_pos ht]
  simp_rw [heatKernel1D_of_pos ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpi : 0 < 4 * Real.pi * t := by positivity
  have hpow : ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ))) ^ (3 : ℕ) = (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]
    norm_num
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpow]
  congr 2
  rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma continuous_heatKernel_right (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  split_ifs with ht
  · exact continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const (4 * t)))
  · exact continuous_const

lemma measurable_heatKernel : Measurable (fun p : ℝ × R3 => heatKernel p.1 p.2) := by
  unfold heatKernel
  have h1 : Measurable (fun p : ℝ × R3 => 4 * Real.pi * p.1) :=
    measurable_const.mul measurable_fst
  have h2 : Measurable (fun p : ℝ × R3 => (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ))) :=
    h1.pow_const (-(3 / 2 : ℝ))
  have h3 : Measurable (fun p : ℝ × R3 => Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) :=
    Real.measurable_exp.comp (((measurable_norm.comp measurable_snd).pow_const 2).neg.div
      (measurable_const.mul measurable_fst))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (h2.mul h3) measurable_const

lemma integral_heatKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, heatKernel1D t x = 1 := by
  simp_rw [heatKernel1D_of_pos ht]
  rw [integral_const_mul]
  have hrew : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t))) =
      (fun x : ℝ => Real.exp (-(4 * t)⁻¹ * x ^ 2)) := by
    ext x; congr 1; ring
  rw [hrew, integral_gaussian]
  have hpi : 0 < 4 * Real.pi * t := by positivity
  have hsqrt : Real.sqrt (Real.pi / (4 * t)⁻¹) = (4 * Real.pi * t) ^ (1 / 2 : ℝ) := by
    rw [div_inv_eq_mul, Real.sqrt_eq_rpow]
    congr 1; ring
  rw [hsqrt, ← Real.rpow_add hpi]
  norm_num

lemma integrable_heatKernel1D {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel1D t) := by
  have hfn : heatKernel1D t = fun x : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * t)⁻¹ * x ^ 2) := by
    ext x
    rw [heatKernel1D_of_pos ht]
    congr 2; ring
  rw [hfn]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- 1D heat kernel semigroup identity: `∫ p_a^{(1)}(x - w) p_b^{(1)}(z - w) dw = p_{a+b}^{(1)}(x - z)`. -/
lemma integral_heatKernel1D_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : ℝ) :
    ∫ w : ℝ, heatKernel1D a (x - w) * heatKernel1D b (z - w) = heatKernel1D (a + b) (x - z) := by
  have hab : 0 < a + b := add_pos ha hb
  simp_rw [heatKernel1D_of_pos ha, heatKernel1D_of_pos hb, heatKernel1D_of_pos hab]
  let m : ℝ := (b * x + a * z) / (a + b)
  let c : ℝ := (a + b) / (4 * a * b)
  have hc : 0 < c := by positivity
  have hpt : ∀ w : ℝ,
      ((4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - w) ^ 2 / (4 * a))) *
      ((4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - w) ^ 2 / (4 * b))) =
      ((4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x - z) ^ 2 / (4 * (a + b)))) * Real.exp (-c * (w - m) ^ 2) := by
    intro w
    have hexp : -(x - w) ^ 2 / (4 * a) + -(z - w) ^ 2 / (4 * b) =
        -(x - z) ^ 2 / (4 * (a + b)) + -c * (w - m) ^ 2 := by
      dsimp only [m, c]
      field_simp [ha.ne', hb.ne', hab.ne']
      ring
    calc ((4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - w) ^ 2 / (4 * a))) *
          ((4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - w) ^ 2 / (4 * b)))
        = (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(x - w) ^ 2 / (4 * a)) * Real.exp (-(z - w) ^ 2 / (4 * b))) := by ring
      _ = (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(x - w) ^ 2 / (4 * a) + -(z - w) ^ 2 / (4 * b)) := by rw [← Real.exp_add]
      _ = (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(x - z) ^ 2 / (4 * (a + b))) * Real.exp (-c * (w - m) ^ 2)) := by
            rw [hexp, Real.exp_add]
      _ = _ := by ring
  simp_rw [hpt, integral_const_mul]
  have hshift : ∫ w : ℝ, Real.exp (-c * (w - m) ^ 2) = Real.sqrt (Real.pi / c) := by
    rw [integral_sub_right_eq_self (fun u : ℝ => Real.exp (-c * u ^ 2)) m, integral_gaussian]
  rw [hshift]
  have hpref : (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (Real.pi / c) = (4 * Real.pi * (a + b)) ^ (-(1 / 2 : ℝ)) := by
    have h1 : Real.pi / c = (4 * Real.pi * a) * (4 * Real.pi * b) / (4 * Real.pi * (a + b)) := by
      dsimp only [c]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [ha.ne', hb.ne', hab.ne', hpi]
    have hsqrt_c : Real.sqrt (Real.pi / c) =
        (4 * Real.pi * a) ^ (1 / 2 : ℝ) * (4 * Real.pi * b) ^ (1 / 2 : ℝ) *
          ((4 * Real.pi * (a + b)) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [h1, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), div_eq_mul_inv]
    rw [hsqrt_c]
    have ha_inv : (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * a) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hb_inv : (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hab_neg : (4 * Real.pi * (a + b)) ^ (-(1 / 2 : ℝ)) =
        ((4 * Real.pi * (a + b)) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by positivity) _
    rw [hab_neg]
    calc (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
          ((4 * Real.pi * a) ^ (1 / 2 : ℝ) * (4 * Real.pi * b) ^ (1 / 2 : ℝ) *
            ((4 * Real.pi * (a + b)) ^ (1 / 2 : ℝ))⁻¹)
        = ((4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * a) ^ (1 / 2 : ℝ)) *
          ((4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (1 / 2 : ℝ)) *
          ((4 * Real.pi * (a + b)) ^ (1 / 2 : ℝ))⁻¹ := by ring
      _ = ((4 * Real.pi * (a + b)) ^ (1 / 2 : ℝ))⁻¹ := by rw [ha_inv, hb_inv, one_mul, one_mul]
  calc (4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x - z) ^ 2 / (4 * (a + b))) * Real.sqrt (Real.pi / c)
      = ((4 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * b) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.pi / c)) * Real.exp (-(x - z) ^ 2 / (4 * (a + b))) := by ring
    _ = (4 * Real.pi * (a + b)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - z) ^ 2 / (4 * (a + b))) := by
        rw [hpref]

/-- Fubini factorization of a separable function over `R3 = EuclideanSpace ℝ (Fin 3)`. -/
lemma integral_R3_prod_fin3 (g : Fin 3 → ℝ → ℝ) :
    ∫ x : R3, (∏ i : Fin 3, g i (x i)) = ∏ i : Fin 3, ∫ t : ℝ, g i t := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : ∫ x : R3, (∏ i : Fin 3, g i (x i)) =
      ∫ y : Fin 3 → ℝ, (∏ i : Fin 3, g i (y i)) := by
    rw [← hmp.integral_comp' (g := fun y : Fin 3 → ℝ => ∏ i : Fin 3, g i (y i))]
    rfl
  rw [h1]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod g

/-- `heatKernel t` is integrable on `R3` for every `t > 0`. -/
lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  have h1 : Integrable (fun x : R3 =>
      (Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : R3), x⟫ : ℂ))).re) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (b := (((4 * t)⁻¹ : ℝ) : ℂ))
      (by simp; positivity) 0 0).re
  have h2 : heatKernel t = fun x : R3 => (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
      (Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : R3), x⟫ : ℂ))).re := by
    ext x
    rw [heatKernel_of_pos ht]
    congr 1
    have hexp : (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : R3), x⟫ : ℂ)) =
        ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
      simp only [zero_mul, add_zero]
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [h2]
  exact h1.const_mul _

lemma integral_heatKernel {t : ℝ} (ht : 0 < t) : ∫ x : R3, heatKernel t x = 1 := by
  simp_rw [heatKernel_eq_prod ht]
  rw [integral_R3_prod_fin3]
  simp [integral_heatKernel1D ht]

/-- 3D heat kernel semigroup identity: `∫ p_a(x - w) p_b(z - w) dw = p_{a+b}(x - z)`. -/
theorem integral_heatKernel_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : R3) :
    ∫ w : R3, heatKernel a (x - w) * heatKernel b (z - w) = heatKernel (a + b) (x - z) := by
  have hpt : ∀ w : R3, heatKernel a (x - w) * heatKernel b (z - w) =
      ∏ i : Fin 3, (heatKernel1D a (x i - w i) * heatKernel1D b (z i - w i)) := fun w => by
    rw [heatKernel_eq_prod ha, heatKernel_eq_prod hb, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hpt]
  rw [integral_R3_prod_fin3 (fun i t => heatKernel1D a (x i - t) * heatKernel1D b (z i - t))]
  simp_rw [integral_heatKernel1D_semigroup ha hb]
  rw [heatKernel_eq_prod (add_pos ha hb)]
  rfl

/-- `lintegral` version of the 3D heat kernel semigroup identity. -/
lemma lintegral_heatKernel_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : R3) :
    ∫⁻ w : R3, ENNReal.ofReal (heatKernel a (x - w) * heatKernel b (z - w)) =
      ENNReal.ofReal (heatKernel (a + b) (x - z)) := by
  have hint : Integrable (fun w : R3 => heatKernel a (x - w) * heatKernel b (z - w)) := by
    have hbd : ∀ w : R3, heatKernel b (z - w) ≤ (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := fun w => by
      rw [heatKernel_of_pos hb]
      have : Real.exp (-‖z - w‖ ^ 2 / (4 * b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      nlinarith [show 0 < (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) by positivity]
    have htrans : Integrable (fun w : R3 => heatKernel a (x - w)) :=
      (integrable_heatKernel ha).comp_sub_left x
    refine Integrable.mono' (htrans.const_mul ((4 * Real.pi * b) ^ (-(3 / 2 : ℝ))))
      ((continuous_heatKernel_right a).comp (continuous_const.sub continuous_id) |>.mul
        ((continuous_heatKernel_right b).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
    have h1 := mul_le_mul_of_nonneg_left (hbd w) (heatKernel_nonneg a (x - w))
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun w => mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)),
    integral_heatKernel_semigroup ha hb x z]

/-- Helper algebraic simplification for the substitution `t = ‖x‖²/(4 s²)` in `4π ∫₀^∞ p_t(x) dt`. -/
private lemma heatKernel_sub_integrand {x : R3} (hx : x ≠ 0) {s : ℝ} (hs : 0 < s) :
    4 * Real.pi * (|-(‖x‖ ^ 2 / (2 * s ^ 3))| * heatKernel (‖x‖ ^ 2 / (4 * s ^ 2)) x) =
      2 / (Real.sqrt Real.pi * ‖x‖) * Real.exp (-s ^ 2) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hφpos : 0 < ‖x‖ ^ 2 / (4 * s ^ 2) := by positivity
  have habs : |-(‖x‖ ^ 2 / (2 * s ^ 3))| = ‖x‖ ^ 2 / (2 * s ^ 3) := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs, heatKernel_of_pos hφpos]
  have h4piφ : 4 * Real.pi * (‖x‖ ^ 2 / (4 * s ^ 2)) = Real.pi * ‖x‖ ^ 2 / s ^ 2 := by
    field_simp [hs.ne']
  have hexp_arg : -‖x‖ ^ 2 / (4 * (‖x‖ ^ 2 / (4 * s ^ 2))) = -s ^ 2 := by
    field_simp [hs.ne', hxn.ne']
  rw [h4piφ, hexp_arg]
  have hpow : (Real.pi * ‖x‖ ^ 2 / s ^ 2) ^ (-(3 / 2 : ℝ)) =
      s ^ 3 / (Real.pi * Real.sqrt Real.pi * ‖x‖ ^ 3) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), inv_div]
    have hx3 : (‖x‖ ^ 2) ^ (3 / 2 : ℝ) = ‖x‖ ^ 3 := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxn.le]; norm_num
    have hs3 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num
    have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hx3, hs3, hpi32]
  rw [hpow]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs.ne', hxn.ne', hpi_ne, hsqrt_ne]
  ring

set_option maxHeartbeats 400000 in
/-- **Heat-kernel representation of the 3D Coulomb potential** (`lintegral` form):
For every `x ≠ 0`, `4π ∫₀^∞ p_t(x) dt = |x|⁻¹`. -/
theorem lintegral_Ioi_heatKernel_eq_coulombG {x : R3} (hx : x ≠ 0) :
    ENNReal.ofReal (4 * Real.pi) *
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatKernel t x) =
      ENNReal.ofReal (coulombG x) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let φ : ℝ → ℝ := fun s => ‖x‖ ^ 2 / (4 * s ^ 2)
  let φ' : ℝ → ℝ := fun s => -(‖x‖ ^ 2 / (2 * s ^ 3))
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Set.Ioi 0) s := fun s hs => by
    have hspos : 0 < s := hs
    have h1 : HasDerivAt (fun u : ℝ => 4 * u ^ 2) (8 * s) s := by
      have := (hasDerivAt_pow 2 s).const_mul 4
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => ‖x‖ ^ 2 / (4 * u ^ 2))
        (-(‖x‖ ^ 2 * (8 * s)) / (4 * s ^ 2) ^ 2) s := by
      simpa using (hasDerivAt_const s (‖x‖ ^ 2)).fun_div h1 (by positivity)
    have heq : -(‖x‖ ^ 2 * (8 * s)) / (4 * s ^ 2) ^ 2 = φ' s := by
      dsimp only [φ']
      field_simp [hspos.ne']
      ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ h
    have hs1 : 0 < s₁ := hs₁
    have hs2 : 0 < s₂ := hs₂
    dsimp only [φ] at h
    have hsq : s₁ ^ 2 = s₂ ^ 2 := by
      field_simp [hs1.ne', hs2.ne'] at h
      exact h.symm
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      dsimp only [φ]; positivity
    · intro ht
      refine ⟨‖x‖ / (2 * Real.sqrt t), by positivity, ?_⟩
      dsimp only [φ]
      rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne', hxn.ne']
      norm_num
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi hderiv hinj (fun t => ENNReal.ofReal (heatKernel t x))
  rw [himg] at hcov
  have hmeas_φ : Measurable φ := by unfold φ; fun_prop
  have hmeas_φ' : Measurable φ' := by unfold φ'; fun_prop
  have hmeas_int : Measurable (fun s : ℝ => ENNReal.ofReal |φ' s| * ENNReal.ofReal (heatKernel (φ s) x)) :=
    (ENNReal.measurable_ofReal.comp hmeas_φ'.abs).mul
      (ENNReal.measurable_ofReal.comp (measurable_heatKernel.comp (hmeas_φ.prodMk measurable_const)))
  rw [hcov, ← lintegral_const_mul _ hmeas_int]
  have hintegrand : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (4 * Real.pi) *
        (ENNReal.ofReal |φ' s| * ENNReal.ofReal (heatKernel (φ s) x)) =
      ENNReal.ofReal (2 / (Real.sqrt Real.pi * ‖x‖) * Real.exp (-s ^ 2)) := by
    intro s hs
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact heatKernel_sub_integrand hx hs
  rw [setLIntegral_congr_fun measurableSet_Ioi hintegrand]
  have hint_g : IntegrableOn (fun s : ℝ => 2 / (Real.sqrt Real.pi * ‖x‖) * Real.exp (-s ^ 2))
      (Set.Ioi 0) volume := by
    have h1 : Integrable (fun s : ℝ => Real.exp (-1 * s ^ 2)) volume :=
      integrable_exp_neg_mul_sq one_pos
    have h2 : (fun s : ℝ => Real.exp (-s ^ 2)) = (fun s : ℝ => Real.exp (-1 * s ^ 2)) := by
      ext s; congr 1; ring
    rw [← h2] at h1
    exact (h1.const_mul _).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (Filter.Eventually.of_forall fun s => by positivity)]
  congr 1
  rw [integral_const_mul]
  have hgauss : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
    have hrew : (fun s : ℝ => Real.exp (-s ^ 2)) = (fun s : ℝ => Real.exp (-1 * s ^ 2)) := by
      ext s; congr 1; ring
    rw [hrew, integral_gaussian_Ioi 1]
    simp
  rw [hgauss]
  unfold coulombG
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne, hxn.ne']

/-! ### Part 2: Coulomb Pairing, Discrepancy, and Heat-Kernel Positivity -/

/-- Coulomb interaction pairing `∬ g(x - z) dμ(x) dν(z)`. -/
noncomputable def coulombPair (μ ν : Measure R3) : ℝ :=
  ∫ p : R3 × R3, coulombG (p.1 - p.2) ∂(μ.prod ν)

/-- Signed Coulomb energy `D(μ - ν) = ∬ g(x - z) d(μ - ν)(x) d(μ - ν)(z)`. -/
noncomputable def coulombDiscrepancy (μ ν : Measure R3) : ℝ :=
  coulombPair μ μ - 2 * coulombPair μ ν + coulombPair ν ν

/-- A finite atom-free measure on `ℝ³` with finite Coulomb self-energy. -/
structure HasFiniteCoulombEnergy (μ : Measure R3) : Prop where
  isFinite : IsFiniteMeasure μ
  singleton_zero : ∀ x : R3, μ {x} = 0
  integrable_self : Integrable (fun p : R3 × R3 => coulombG (p.1 - p.2)) (μ.prod μ)

/-- Heat-kernel smoothing `(p_t * μ)(w) = ∫ p_t(x - w) dμ(x)`. -/
noncomputable def heatConv (t : ℝ) (μ : Measure R3) (w : R3) : ℝ :=
  ∫ x : R3, heatKernel t (x - w) ∂μ

lemma integrable_heatKernel_measure {t : ℝ} (ht : 0 < t) (μ : Measure R3) [IsFiniteMeasure μ]
    (w : R3) : Integrable (fun x : R3 => heatKernel t (x - w)) μ := by
  have hbd : ∀ x : R3, ‖heatKernel t (x - w)‖ ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos ht]
    have : Real.exp (-‖x - w‖ ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    nlinarith [show 0 < (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) by positivity]
  exact Integrable.mono' (integrable_const _)
    ((continuous_heatKernel_right t).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)

lemma heatConv_nonneg (t : ℝ) (μ : Measure R3) (w : R3) : 0 ≤ heatConv t μ w :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

lemma continuousOn_heatConv (μ : Measure R3) [IsFiniteMeasure μ] :
    ContinuousOn (fun p : ℝ × R3 => heatConv p.1 μ p.2) {p : ℝ × R3 | 0 < p.1} := by
  intro p₀ hp₀
  have ht₀ : 0 < p₀.1 := hp₀
  refine (continuousAt_of_dominated (F := fun (p : ℝ × R3) (x : R3) => heatKernel p.1 (x - p.2))
    (bound := fun _ : R3 => (4 * Real.pi * (p₀.1 / 2)) ^ (-(3 / 2 : ℝ)))
    ?_ ?_ (integrable_const _) ?_).continuousWithinAt
  · exact Filter.Eventually.of_forall fun p =>
      ((continuous_heatKernel_right p.1).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · have hnhds : {p : ℝ × R3 | p₀.1 / 2 < p.1} ∈ nhds p₀ :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by linarith : p₀.1 / 2 < p₀.1)
    filter_upwards [hnhds] with p hp
    refine Filter.Eventually.of_forall fun x => ?_
    have hp_pos : 0 < p.1 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hp_pos]
    have hexp : Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hpow : (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * (p₀.1 / 2)) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
    calc (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1))
        ≤ (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
      _ ≤ (4 * Real.pi * (p₀.1 / 2)) ^ (-(3 / 2 : ℝ)) := by linarith
  · refine Filter.Eventually.of_forall fun x => ?_
    have hloc : (fun p : ℝ × R3 => heatKernel p.1 (x - p.2)) =ᶠ[nhds p₀]
        (fun p : ℝ × R3 => (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1))) := by
      have hnhds : {p : ℝ × R3 | 0 < p.1} ∈ nhds p₀ :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds ht₀
      filter_upwards [hnhds] with p hp
      exact heatKernel_of_pos hp (x - p.2)
    refine ContinuousAt.congr ?_ hloc.symm
    have h4pi_ne : 4 * Real.pi * p₀.1 ≠ 0 := ne_of_gt (by positivity)
    have h4_ne : 4 * p₀.1 ≠ 0 := ne_of_gt (by positivity)
    have h1 : ContinuousAt (fun p : ℝ × R3 => (4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ))) p₀ :=
      ((continuousAt_const.mul continuousAt_fst).rpow_const (Or.inl h4pi_ne))
    have h2 : ContinuousAt (fun p : ℝ × R3 => Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1))) p₀ :=
      Real.continuous_exp.continuousAt.comp
        ((((continuousAt_const.sub continuousAt_snd).norm.pow 2).neg).div
          (continuousAt_const.mul continuousAt_fst) h4_ne)
    exact h1.mul h2

lemma measurable_heatConv (μ : Measure R3) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × R3 => heatConv p.1 μ p.2) := by
  have hopen : IsOpen {p : ℝ × R3 | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hcont := continuousOn_heatConv μ
  have hind : (fun p : ℝ × R3 => heatConv p.1 μ p.2) =
      ({p : ℝ × R3 | 0 < p.1}).indicator (fun p : ℝ × R3 => heatConv p.1 μ p.2) := by
    ext p
    by_cases hp : 0 < p.1
    · simp [Set.indicator_of_mem, hp]
    · simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hp, not_false_eq_true]
      unfold heatConv heatKernel
      simp [hp]
  rw [hind]
  refine measurable_of_isOpen fun s hs => ?_
  have hopen_inter : IsOpen ({p : ℝ × R3 | 0 < p.1} ∩ (fun p : ℝ × R3 => heatConv p.1 μ p.2) ⁻¹' s) :=
    hcont.isOpen_inter_preimage hopen hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have heq : ({p : ℝ × R3 | 0 < p.1}).indicator (fun p : ℝ × R3 => heatConv p.1 μ p.2) ⁻¹' s =
        ({p : ℝ × R3 | 0 < p.1} ∩ (fun p : ℝ × R3 => heatConv p.1 μ p.2) ⁻¹' s) ∪
          {p : ℝ × R3 | 0 < p.1}ᶜ := by
      ext p
      by_cases hp : 0 < p.1
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp, h0]
    rw [heq]
    exact hopen_inter.measurableSet.union hopen.measurableSet.compl
  · have heq : ({p : ℝ × R3 | 0 < p.1}).indicator (fun p : ℝ × R3 => heatConv p.1 μ p.2) ⁻¹' s =
        {p : ℝ × R3 | 0 < p.1} ∩ (fun p : ℝ × R3 => heatConv p.1 μ p.2) ⁻¹' s := by
      ext p
      by_cases hp : 0 < p.1
      · simp [Set.indicator_of_mem, hp]
      · simp [Set.indicator_of_notMem, hp, h0]
    rw [heq]
    exact hopen_inter.measurableSet

lemma ofReal_heatConv {t : ℝ} (ht : 0 < t) (μ : Measure R3) [IsFiniteMeasure μ] (w : R3) :
    ENNReal.ofReal (heatConv t μ w) = ∫⁻ x : R3, ENNReal.ofReal (heatKernel t (x - w)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_measure ht μ w)
    (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _)

/-- Product measure of two finite measures has zero diagonal whenever the second vanishes on singletons. -/
lemma prod_diag_eq_zero (μ ν : Measure R3) [SFinite μ] [SFinite ν] (hν0 : ∀ x : R3, ν {x} = 0) :
    (μ.prod ν) {p : R3 × R3 | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : R3 × R3 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have hsec : ∀ x : R3, ν (Prod.mk x ⁻¹' {p : R3 × R3 | p.1 = p.2}) = 0 := fun x => by
    have : Prod.mk x ⁻¹' {p : R3 × R3 | p.1 = p.2} = {x} := by ext z; simp [eq_comm]
    rw [this]
    exact hν0 x
  simp_rw [hsec]
  simp

/-- Fundamental `lintegral` Tonelli identity:
`∫⁻ g(x - z) d(μ × ν) = 4π ∫⁻_{t > 0} ∫⁻_w (p_{t/2} * μ)(w) (p_{t/2} * ν)(w) dw dt`. -/
lemma lintegral_coulombG_prod_eq_heat (μ ν : Measure R3)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν0 : ∀ x : R3, ν {x} = 0) :
    ∫⁻ p : R3 × R3, ENNReal.ofReal (coulombG (p.1 - p.2)) ∂(μ.prod ν) =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ∫⁻ w : R3, ENNReal.ofReal (heatConv (t / 2) μ w * heatConv (t / 2) ν w) := by
  have hae_ne : ∀ᵐ p : R3 × R3 ∂(μ.prod ν), p.1 - p.2 ≠ 0 := by
    rw [ae_iff]
    have hset : {p : R3 × R3 | ¬ p.1 - p.2 ≠ 0} = {p : R3 × R3 | p.1 = p.2} := by
      ext p; simp [sub_eq_zero]
    rw [hset]
    exact prod_diag_eq_zero μ ν hν0
  have hae_eq : ∀ᵐ p : R3 × R3 ∂(μ.prod ν),
      ENNReal.ofReal (coulombG (p.1 - p.2)) =
        ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatKernel t (p.1 - p.2)) := by
    filter_upwards [hae_ne] with p hp
    exact (lintegral_Ioi_heatKernel_eq_coulombG hp).symm
  rw [lintegral_congr_ae hae_eq]
  have hmeas_t : Measurable (fun q : (R3 × R3) × ℝ => ENNReal.ofReal (heatKernel q.2 (q.1.1 - q.1.2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_heatKernel.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))))
  rw [lintegral_const_mul _ (hmeas_t.lintegral_prod_right')]
  congr 1
  rw [lintegral_lintegral_swap hmeas_t.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht2 : 0 < t / 2 := half_pos ht
  have hsemi : ∀ p : R3 × R3,
      ENNReal.ofReal (heatKernel t (p.1 - p.2)) =
        ∫⁻ w : R3, ENNReal.ofReal (heatKernel (t / 2) (p.1 - w)) *
          ENNReal.ofReal (heatKernel (t / 2) (p.2 - w)) := fun p => by
    have h1 := lintegral_heatKernel_semigroup ht2 ht2 p.1 p.2
    rw [add_halves t] at h1
    rw [← h1]
    refine lintegral_congr fun w => ?_
    exact ENNReal.ofReal_mul (heatKernel_nonneg _ _)
  simp_rw [hsemi]
  have hmeas_w : Measurable (fun q : (R3 × R3) × R3 =>
      ENNReal.ofReal (heatKernel (t / 2) (q.1.1 - q.2)) *
      ENNReal.ofReal (heatKernel (t / 2) (q.1.2 - q.2))) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel_right (t / 2)).measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
    (ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel_right (t / 2)).measurable.comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  rw [lintegral_lintegral_swap hmeas_w.aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_mul (heatConv_nonneg _ _ _),
    ofReal_heatConv ht2 μ w, ofReal_heatConv ht2 ν w]
  have hmf : Measurable (fun x : R3 => ENNReal.ofReal (heatKernel (t / 2) (x - w))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel_right (t / 2)).measurable.comp (measurable_id.sub measurable_const))
  have hmp : AEMeasurable (fun p : R3 × R3 =>
      ENNReal.ofReal (heatKernel (t / 2) (p.1 - w)) *
      ENNReal.ofReal (heatKernel (t / 2) (p.2 - w))) (μ.prod ν) :=
    ((hmf.comp measurable_fst).mul (hmf.comp measurable_snd)).aemeasurable
  rw [lintegral_prod _ hmp]
  simp_rw [lintegral_const_mul _ hmf]
  rw [lintegral_mul_const _ hmf]

/-- Joint `L²` integrability of `(t, w) ↦ p_{t/2} * μ(w)` on `(0, ∞) × ℝ³` for finite Coulomb energy. -/
lemma integrable_heatConv_sq {μ : Measure R3} (hμ : HasFiniteCoulombEnergy μ) :
    Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2) ^ 2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have := hμ.isFinite
  have hmeas : Measurable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2) ^ 2) :=
    ((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ p : ℝ × R3, ‖(heatConv (p.1 / 2) μ p.2) ^ 2‖ₑ
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ w : R3, ENNReal.ofReal (heatConv (t / 2) μ w * heatConv (t / 2) μ w) := by
    have hpt : ∀ p : ℝ × R3, ‖(heatConv (p.1 / 2) μ p.2) ^ 2‖ₑ =
        ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) μ p.2) := fun p => by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), sq]
    simp_rw [hpt]
    have hm : AEMeasurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) μ p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).mul
         ((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)))).aemeasurable
    rw [lintegral_prod _ hm]
  rw [heq]
  have hton := lintegral_coulombG_prod_eq_heat μ μ hμ.singleton_zero
  have hfin_lhs : ∫⁻ p : R3 × R3, ENNReal.ofReal (coulombG (p.1 - p.2)) ∂(μ.prod μ) < ⊤ := by
    have h1 := hμ.integrable_self.2
    rw [HasFiniteIntegral] at h1
    simpa [Real.eNorm_eq_ofReal (coulombG_nonneg _)] using h1
  rw [hton] at hfin_lhs
  have h4pi_ne : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top h4pi_ne] at hfin_lhs
  exact lt_irrefl ⊤ hfin_lhs

/-- Cross-term integrability: if `μ, ν` have finite Coulomb energy, then
`(t, w) ↦ p_{t/2}*μ(w) · p_{t/2}*ν(w)` is integrable on `(0, ∞) × ℝ³` and
`g(x - z)` is integrable on `μ × ν`. -/
lemma integrable_heatConv_mul {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    Integrable (fun p : ℝ × R3 => heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have := hμ.isFinite
  have := hν.isFinite
  have hmeas : Measurable (fun p : ℝ × R3 => heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2) :=
    ((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).mul
      ((measurable_heatConv ν).comp ((measurable_fst.div_const 2).prodMk measurable_snd))
  have hdom : Integrable (fun p : ℝ × R3 =>
      (1 / 2 : ℝ) * ((heatConv (p.1 / 2) μ p.2) ^ 2 + (heatConv (p.1 / 2) ν p.2) ^ 2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((integrable_heatConv_sq hμ).add (integrable_heatConv_sq hν)).const_mul _
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatConv_nonneg _ _ _) (heatConv_nonneg _ _ _))]
  nlinarith [sq_nonneg (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2)]

lemma integrable_coulombG_prod {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    Integrable (fun p : R3 × R3 => coulombG (p.1 - p.2)) (μ.prod ν) := by
  have := hμ.isFinite
  have := hν.isFinite
  have hmeas : Measurable (fun p : R3 × R3 => coulombG (p.1 - p.2)) :=
    measurable_norm.inv.comp (measurable_fst.sub measurable_snd)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h1 : ∀ p : R3 × R3, ‖coulombG (p.1 - p.2)‖ₑ = ENNReal.ofReal (coulombG (p.1 - p.2)) := fun p =>
    Real.eNorm_eq_ofReal (coulombG_nonneg _)
  simp_rw [h1]
  rw [lintegral_coulombG_prod_eq_heat μ ν hν.singleton_zero]
  have hfin := (integrable_heatConv_mul hμ hν).2
  rw [HasFiniteIntegral] at hfin
  have heq : ∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ w : R3, ENNReal.ofReal (heatConv (t / 2) μ w * heatConv (t / 2) ν w) =
      ∫⁻ p : ℝ × R3, ‖heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2‖ₑ
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hpt : ∀ p : ℝ × R3, ‖heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2‖ₑ =
        ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2) := fun p =>
      Real.eNorm_eq_ofReal (mul_nonneg (heatConv_nonneg _ _ _) (heatConv_nonneg _ _ _))
    simp_rw [hpt]
    have hm : AEMeasurable (fun p : ℝ × R3 =>
        ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).mul
         ((measurable_heatConv ν).comp ((measurable_fst.div_const 2).prodMk measurable_snd)))).aemeasurable
    rw [lintegral_prod _ hm]
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Exact heat-kernel representation of `coulombPair μ ν`. -/
theorem coulombPair_eq_heatIntegral {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    coulombPair μ ν =
      4 * Real.pi * ∫ p : ℝ × R3, heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have := hμ.isFinite
  have := hν.isFinite
  have hint_g := integrable_coulombG_prod hμ hν
  have hint_h := integrable_heatConv_mul hμ hν
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_g
    (Filter.Eventually.of_forall fun _ => coulombG_nonneg _)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_h
    (Filter.Eventually.of_forall fun _ => mul_nonneg (heatConv_nonneg _ _ _) (heatConv_nonneg _ _ _))
  have hton := lintegral_coulombG_prod_eq_heat μ ν hν.singleton_zero
  have hm : AEMeasurable (fun p : ℝ × R3 =>
      ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).mul
       ((measurable_heatConv ν).comp ((measurable_fst.div_const 2).prodMk measurable_snd)))).aemeasurable
  have hprod : ∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ w : R3, ENNReal.ofReal (heatConv (t / 2) μ w * heatConv (t / 2) ν w) =
      ∫⁻ p : ℝ × R3, ENNReal.ofReal (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (lintegral_prod _ hm).symm
  rw [hprod, ← h2, ← ENNReal.ofReal_mul (by positivity), ← h1] at hton
  have hnonneg1 : 0 ≤ coulombPair μ ν := integral_nonneg fun _ => coulombG_nonneg _
  have hnonneg2 : 0 ≤ 4 * Real.pi * ∫ p : ℝ × R3,
      heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ =>
      mul_nonneg (heatConv_nonneg _ _ _) (heatConv_nonneg _ _ _))
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).mp hton

lemma coulombPair_comm {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    coulombPair μ ν = coulombPair ν μ := by
  rw [coulombPair_eq_heatIntegral hμ hν, coulombPair_eq_heatIntegral hν hμ]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)

/-- **Heat-kernel representation of Coulomb discrepancy** (Section 2, p. 5):
`D(μ - ν) = 4π ∫₀^∞ ∫_{ℝ³} (p_{t/2}*μ(w) - p_{t/2}*ν(w))² dw dt`. -/
theorem coulombDiscrepancy_eq_heatIntegral {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    coulombDiscrepancy μ ν =
      4 * Real.pi * ∫ p : ℝ × R3, (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  unfold coulombDiscrepancy
  rw [coulombPair_eq_heatIntegral hμ hμ, coulombPair_eq_heatIntegral hμ hν,
    coulombPair_eq_heatIntegral hν hν]
  let m := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3)
  have h1 : Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2) ^ 2) m := integrable_heatConv_sq hμ
  have h2 : Integrable (fun p : ℝ × R3 => 2 * (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2)) m :=
    (integrable_heatConv_mul hμ hν).const_mul 2
  have h12 : Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2) ^ 2 -
      2 * (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2)) m := h1.sub h2
  have h3 : Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) ν p.2) ^ 2) m := integrable_heatConv_sq hν
  have hexpand : (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2) =
      (fun p : ℝ × R3 => ((heatConv (p.1 / 2) μ p.2) ^ 2 -
        2 * (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2)) +
        (heatConv (p.1 / 2) ν p.2) ^ 2) := by
    ext p; ring
  rw [show (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3) = m from rfl]
  rw [hexpand, integral_add h12 h3, integral_sub h1 h2, integral_const_mul]
  have hsq1 : (fun p : ℝ × R3 => heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) μ p.2) =
      (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2) ^ 2) := by ext p; ring
  have hsq2 : (fun p : ℝ × R3 => heatConv (p.1 / 2) ν p.2 * heatConv (p.1 / 2) ν p.2) =
      (fun p : ℝ × R3 => (heatConv (p.1 / 2) ν p.2) ^ 2) := by ext p; ring
  rw [hsq1, hsq2]
  ring

/-- **Positive definiteness of the 3D Coulomb kernel**: `D(μ - ν) ≥ 0`. -/
theorem coulombDiscrepancy_nonneg {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    0 ≤ coulombDiscrepancy μ ν := by
  rw [coulombDiscrepancy_eq_heatIntegral hμ hν]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- Symmetric version `D(μ - ν) = D(ν - μ)`. -/
lemma coulombDiscrepancy_comm {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν) :
    coulombDiscrepancy μ ν = coulombDiscrepancy ν μ := by
  unfold coulombDiscrepancy
  rw [coulombPair_comm hμ hν]
  ring

/-- Triangle inequality for `√(D(· - ·))`. -/
lemma sqrt_coulombDiscrepancy_triangle {μ ν ρ : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν)
    (hρ : HasFiniteCoulombEnergy ρ) :
    Real.sqrt (coulombDiscrepancy μ ρ) ≤
      Real.sqrt (coulombDiscrepancy μ ν) + Real.sqrt (coulombDiscrepancy ν ρ) := by
  rw [coulombDiscrepancy_eq_heatIntegral hμ hρ,
    coulombDiscrepancy_eq_heatIntegral hμ hν,
    coulombDiscrepancy_eq_heatIntegral hν hρ]
  let m := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3)
  let A : ℝ × R3 → ℝ := fun p => heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2
  let B : ℝ × R3 → ℝ := fun p => heatConv (p.1 / 2) ν p.2 - heatConv (p.1 / 2) ρ p.2
  have hA2 : Integrable (fun p => (A p) ^ 2) m := by
    have : (fun p => (A p) ^ 2) = fun p => (heatConv (p.1 / 2) μ p.2) ^ 2 -
        2 * (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2) + (heatConv (p.1 / 2) ν p.2) ^ 2 := by
      ext p; dsimp only [A]; ring
    rw [this]
    exact ((integrable_heatConv_sq hμ).sub ((integrable_heatConv_mul hμ hν).const_mul 2)).add
      (integrable_heatConv_sq hν)
  have hB2 : Integrable (fun p => (B p) ^ 2) m := by
    have : (fun p => (B p) ^ 2) = fun p => (heatConv (p.1 / 2) ν p.2) ^ 2 -
        2 * (heatConv (p.1 / 2) ν p.2 * heatConv (p.1 / 2) ρ p.2) + (heatConv (p.1 / 2) ρ p.2) ^ 2 := by
      ext p; dsimp only [B]; ring
    rw [this]
    exact ((integrable_heatConv_sq hν).sub ((integrable_heatConv_mul hν hρ).const_mul 2)).add
      (integrable_heatConv_sq hρ)
  have hAB : Integrable (fun p => A p * B p) m := by
    have hmeas : Measurable (fun p => A p * B p) := by
      have := hμ.isFinite; have := hν.isFinite; have := hρ.isFinite
      exact (((measurable_heatConv μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sub
        ((measurable_heatConv ν).comp ((measurable_fst.div_const 2).prodMk measurable_snd))).mul
        (((measurable_heatConv ν).comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sub
        ((measurable_heatConv ρ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)))
    refine Integrable.mono' ((hA2.add hB2).const_mul (1 / 2 : ℝ)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have h1 : |A p * B p| ≤ (1 / 2 : ℝ) * ((A p) ^ 2 + (B p) ^ 2) := by
      rcases abs_cases (A p * B p) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · nlinarith [sq_nonneg (A p - B p)]
      · nlinarith [sq_nonneg (A p + B p)]
    exact h1
  -- Cauchy-Schwarz: ∫ A*B ≤ √(∫ A²) √(∫ B²)
  have hCS : ∫ p, A p * B p ∂m ≤ Real.sqrt (∫ p, (A p) ^ 2 ∂m) * Real.sqrt (∫ p, (B p) ^ 2 ∂m) := by
    have hIA : 0 ≤ ∫ p, (A p) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
    have hIB : 0 ≤ ∫ p, (B p) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : ∫ p, (A p) ^ 2 ∂m = 0
    · have hae0 : ∀ᵐ p ∂m, (A p) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA2).mp hA0
      have hAB0 : ∫ p, A p * B p ∂m = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with p hp
        have : A p = 0 := sq_eq_zero_iff.mp hp
        simp [this]
      rw [hAB0, hA0, Real.sqrt_zero, zero_mul]
    · have hApos : 0 < ∫ p, (A p) ^ 2 ∂m := lt_of_le_of_ne hIA (Ne.symm hA0)
      let t : ℝ := (∫ p, A p * B p ∂m) / (∫ p, (A p) ^ 2 ∂m)
      have hnonneg : 0 ≤ ∫ p, (t * A p - B p) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun p => (t * A p - B p) ^ 2) =
          fun p => ((t ^ 2) * (A p) ^ 2 - (2 * t) * (A p * B p)) + (B p) ^ 2 := by
        ext p; ring
      have htA2 : Integrable (fun p => (t ^ 2) * (A p) ^ 2) m := hA2.const_mul (t ^ 2)
      have htAB : Integrable (fun p => (2 * t) * (A p * B p)) m := hAB.const_mul (2 * t)
      have hsub_int : Integrable (fun p => (t ^ 2) * (A p) ^ 2 - (2 * t) * (A p * B p)) m :=
        htA2.sub htAB
      rw [hexp, integral_add hsub_int hB2, integral_sub htA2 htAB,
        integral_const_mul, integral_const_mul] at hnonneg
      have hsq_le : (∫ p, A p * B p ∂m) ^ 2 ≤ (∫ p, (A p) ^ 2 ∂m) * (∫ p, (B p) ^ 2 ∂m) := by
        dsimp only [t] at hnonneg
        have hmul := mul_nonneg hApos.le hnonneg
        have halg : (∫ p, (A p) ^ 2 ∂m) * (((∫ p, A p * B p ∂m) / ∫ p, (A p) ^ 2 ∂m) ^ 2 *
            ∫ p, (A p) ^ 2 ∂m - 2 * ((∫ p, A p * B p ∂m) / ∫ p, (A p) ^ 2 ∂m) *
            ∫ p, A p * B p ∂m + ∫ p, (B p) ^ 2 ∂m) =
            (∫ p, (A p) ^ 2 ∂m) * (∫ p, (B p) ^ 2 ∂m) - (∫ p, A p * B p ∂m) ^ 2 := by
          field_simp [hApos.ne']
          ring
        linarith
      calc ∫ p, A p * B p ∂m
          ≤ Real.sqrt ((∫ p, A p * B p ∂m) ^ 2) := le_trans (le_abs_self _) (Real.sqrt_sq_eq_abs _).symm.le
        _ ≤ Real.sqrt ((∫ p, (A p) ^ 2 ∂m) * (∫ p, (B p) ^ 2 ∂m)) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (∫ p, (A p) ^ 2 ∂m) * Real.sqrt (∫ p, (B p) ^ 2 ∂m) := Real.sqrt_mul hIA _
  have hsum : (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ρ p.2) ^ 2) =
      fun p => ((A p) ^ 2 + 2 * (A p * B p)) + (B p) ^ 2 := by
    ext p; dsimp only [A, B]; ring
  have h2AB : Integrable (fun p => 2 * (A p * B p)) m := hAB.const_mul 2
  have hA2AB : Integrable (fun p => (A p) ^ 2 + 2 * (A p * B p)) m := hA2.add h2AB
  rw [show (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3) = m from rfl]
  rw [hsum, integral_add hA2AB hB2, integral_add hA2 h2AB, integral_const_mul]
  have h4pi : 0 ≤ 4 * Real.pi := by positivity
  rw [Real.sqrt_mul h4pi, Real.sqrt_mul h4pi, Real.sqrt_mul h4pi, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hIA : 0 ≤ ∫ p, (A p) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hIB : 0 ≤ ∫ p, (B p) ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hsq : ∫ p, (A p) ^ 2 ∂m + 2 * ∫ p, A p * B p ∂m + ∫ p, (B p) ^ 2 ∂m ≤
      (Real.sqrt (∫ p, (A p) ^ 2 ∂m) + Real.sqrt (∫ p, (B p) ^ 2 ∂m)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hIA, Real.sq_sqrt hIB]
    linarith
  calc Real.sqrt (∫ p, (A p) ^ 2 ∂m + 2 * ∫ p, A p * B p ∂m + ∫ p, (B p) ^ 2 ∂m)
      ≤ Real.sqrt ((Real.sqrt (∫ p, (A p) ^ 2 ∂m) + Real.sqrt (∫ p, (B p) ^ 2 ∂m)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ p, (A p) ^ 2 ∂m) + Real.sqrt (∫ p, (B p) ^ 2 ∂m) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ColdMeanField

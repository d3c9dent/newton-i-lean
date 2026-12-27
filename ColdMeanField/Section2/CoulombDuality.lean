import Mathlib
import ColdMeanField.Section2.HeatKernel

/-!
# Section 2: Sharp `Ḣ⁻¹` Duality for the 3D Coulomb Energy

Using the heat-kernel representation from `HeatKernel.lean`, this module establishes
both directions of `D(μ - ν) = 4π ‖μ - ν‖_{Ḣ⁻¹}²` without Fourier transforms or
Sobolev completions:
1. **Upper bound on pairings (`abs_integral_sub_le_coulombDiscrepancy_C1` and
   `abs_integral_sub_le_coulombDiscrepancy_lipschitz`)**:
   - For `f ∈ C_c¹(ℝ³)`, `|∫ f dμ - ∫ f dν| ≤ (4π)^{-1/2} √D(μ - ν) ‖∇f‖_{L²}`.
   - For `K`-Lipschitz `f` supported in `closedBall 0 S`,
     `|∫ f dμ - ∫ f dν| ≤ (4π)^{-1/2} √D(μ - ν) · K · √(4/3 · π S³)`.
2. **Lower bound / duality attainment (`coulombDiscrepancy_le_of_hdot_bound`)**:
   - For compactly supported `μ, ν` with finite Coulomb energy, if
     `|∫ f dμ - ∫ f dν| ≤ A ‖∇f‖_{L²}` for all `f ∈ C_c¹(ℝ³)`, then `D(μ - ν) ≤ 4π A²`.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory

namespace ColdMeanField

/-! ### Part 1: Partial Derivatives, Laplacian, and Heat Equation for `heatKernel` -/

/-- Partial derivative `∂_k p_t(x) = -(x_k / (2t)) p_t(x)` of the 3D heat kernel. -/
noncomputable def heatKernelGrad (t : ℝ) (x : R3) (k : Fin 3) : ℝ :=
  -(x k / (2 * t)) * heatKernel t x

/-- Laplacian `Δ p_t(x) = (|x|²/(4t²) - 3/(2t)) p_t(x)` of the 3D heat kernel. -/
noncomputable def heatKernelLap (t : ℝ) (x : R3) : ℝ :=
  (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) * heatKernel t x

/-- Basis vector `e_k` in `R3`. -/
noncomputable def eVec (k : Fin 3) : R3 :=
  EuclideanSpace.single k (1 : ℝ)

lemma eVec_apply (k j : Fin 3) : (eVec k) j = if j = k then 1 else 0 := by
  simp only [eVec, EuclideanSpace.single, PiLp.single_apply]

lemma hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (x : R3) :
    HasDerivAt (fun s : ℝ => heatKernel s x) (heatKernelLap t x) t := by
  have hloc : (fun s : ℝ => heatKernel s x) =ᶠ[nhds t]
      (fun s : ℝ => (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * s))) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact heatKernel_of_pos hs x
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have h1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi)) t := by
    convert h1.rpow_const (Or.inl (by positivity)) using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ => -‖x‖ ^ 2 / (4 * s))
      (‖x‖ ^ 2 / (4 * t ^ 2)) t := by
    have ha : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hd := (hasDerivAt_const t (-‖x‖ ^ 2)).div ha (by positivity)
    convert hd using 1
    field_simp [ht.ne']
    ring
  have h4 := h2.mul h3.exp
  convert h4 using 1
  rw [heatKernelLap, heatKernel_of_pos ht]
  have hpi : 0 < 4 * Real.pi * t := by positivity
  have hrpow : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi * t) =
      (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by
    conv_rhs => rw [show -(3 / 2 : ℝ) = (-(3 / 2 : ℝ) - 1) + 1 by ring]
    rw [Real.rpow_add hpi, Real.rpow_one]
  have hsplit : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi) =
      (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) / t := by
    have := congrArg (fun z => z / t) hrpow
    rw [← this]
    field_simp [ht.ne']
  symm
  calc (-(3 / 2 : ℝ) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi)) *
        Real.exp (-‖x‖ ^ 2 / (4 * t)) +
        (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2)))
      = (-(3 / 2 : ℝ) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ) - 1) * (4 * Real.pi))) *
          Real.exp (-‖x‖ ^ 2 / (4 * t)) +
        (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)) *
          (‖x‖ ^ 2 / (4 * t ^ 2)) := by ring
    _ = (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) *
          ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
        rw [hsplit]
        field_simp [ht.ne']
        ring

lemma hasDerivAt_heatKernel_coord {t : ℝ} (ht : 0 < t) (x : R3) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => heatKernel t (x + s • eVec k)) (heatKernelGrad t x k) 0 := by
  simp_rw [heatKernel_of_pos ht]
  have hnorm : ∀ s : ℝ, ‖x + s • eVec k‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * x k + s ^ 2 := fun s => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hek : ‖eVec k‖ = 1 := by simp [eVec]
    have hinner : ⟪x, eVec k⟫ = x k := by
      simp [eVec, EuclideanSpace.inner_single_right]
    rw [hek, hinner]
    ring
  simp_rw [hnorm]
  have harg : HasDerivAt (fun s : ℝ => -(‖x‖ ^ 2 + 2 * s * x k + s ^ 2) / (4 * t))
      (-(x k / (2 * t))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * s * x k + s ^ 2) (2 * x k) 0 := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s * x k) (2 * x k) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x k)
        simpa using this
      have hb : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).fun_add ha).fun_add hb
    have h2 := (h1.neg).div_const (4 * t)
    convert h2 using 1
    field_simp [ht.ne']
    ring
  have h3 := (harg.exp).const_mul ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)))
  convert h3 using 1
  rw [heatKernelGrad, heatKernel_of_pos ht]
  simp only [mul_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
  ring

lemma hasDerivAt_heatKernelGrad_coord {t : ℝ} (ht : 0 < t) (x : R3) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => heatKernelGrad t (x + s • eVec k) k)
      (((x k) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x) 0 := by
  have hcoord : ∀ s : ℝ, (x + s • eVec k) k = x k + s := fun s => by
    simp [PiLp.add_apply, PiLp.smul_apply, eVec_apply]
  have hrew : (fun s : ℝ => heatKernelGrad t (x + s • eVec k) k) =
      (fun s : ℝ => -((x k + s) / (2 * t)) * heatKernel t (x + s • eVec k)) := by
    ext s; simp [heatKernelGrad, hcoord]
  rw [hrew]
  have h1 : HasDerivAt (fun s : ℝ => -((x k + s) / (2 * t))) (-(1 / (2 * t))) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    have ha := ((hasDerivAt_const (0 : ℝ) (x k)).fun_add h0).div_const (2 * t)
    convert ha.neg using 1
    ring
  have h2 := h1.mul (hasDerivAt_heatKernel_coord ht x k)
  convert h2 using 1
  simp only [zero_smul, add_zero, heatKernelGrad]
  field_simp [ht.ne']
  ring

lemma sum_heatKernel_second_deriv (t : ℝ) (x : R3) :
    ∑ k : Fin 3, ((x k) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel t x = heatKernelLap t x := by
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm : ∑ k : Fin 3, (x k) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, heatKernelLap]
  ring

/-- Elementary Gaussian decay bound: for `u ≥ 0`, `u * exp(-u) ≤ 1`. -/
lemma mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u + 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- For `u ≥ 0`, `u² * exp(-u) ≤ 4`. -/
lemma sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 := by
  have h1 := mul_exp_neg_le_one (div_nonneg hu (by norm_num : (0 : ℝ) ≤ 2))
  have hsq := mul_self_le_mul_self (by positivity) h1
  have h2 : (u / 2 * Real.exp (-(u / 2))) * (u / 2 * Real.exp (-(u / 2))) =
      u ^ 2 / 4 * Real.exp (-u) := by
    calc (u / 2 * Real.exp (-(u / 2))) * (u / 2 * Real.exp (-(u / 2)))
        = (u ^ 2 / 4) * (Real.exp (-(u / 2)) * Real.exp (-(u / 2))) := by ring
      _ = (u ^ 2 / 4) * Real.exp (-(u / 2) + -(u / 2)) := by rw [← Real.exp_add]
      _ = u ^ 2 / 4 * Real.exp (-u) := by congr 2; ring
  rw [h2] at hsq
  linarith

/-- Gaussian tail dominance: for `t > 0`, `|heatKernelGrad t x k| ≤ C_t · heatKernel (2*t) x`. -/
lemma abs_heatKernelGrad_le {t : ℝ} (ht : 0 < t) (x : R3) (k : Fin 3) :
    |heatKernelGrad t x k| ≤ (4 / Real.sqrt t) * heatKernel (2 * t) x := by
  rw [heatKernelGrad, heatKernel_of_pos ht, heatKernel_of_pos (by linarith)]
  have hxk : |x k| ≤ ‖x‖ := by
    calc |x k| = ‖x k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x k
  have h1 : |-(x k / (2 * t)) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)))| =
      (|x k| / (2 * t)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * t),
      abs_of_pos (by positivity : 0 < (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t)))]
    ring
  rw [h1]
  have hexp_split : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
      Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  have hlin : (‖x‖ / Real.sqrt (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 1 := by
    have hu : 0 ≤ ‖x‖ / Real.sqrt (8 * t) := by positivity
    have hsq : (‖x‖ / Real.sqrt (8 * t)) ^ 2 = ‖x‖ ^ 2 / (8 * t) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hle : ‖x‖ / Real.sqrt (8 * t) ≤ 1 + (‖x‖ / Real.sqrt (8 * t)) ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ / Real.sqrt (8 * t) - 1 / 2)]
    have hexp_ge : 1 + ‖x‖ ^ 2 / (8 * t) ≤ Real.exp (‖x‖ ^ 2 / (8 * t)) := by
      linarith [Real.add_one_le_exp (‖x‖ ^ 2 / (8 * t))]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [hsq]
  have hpow : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
      2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) := by
    have h2 : 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) := by ring
    conv_rhs => rw [h2, Real.mul_rpow (by positivity) (by positivity)]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    norm_num
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  have hsqrt8 : Real.sqrt (8 * t) = 2 * Real.sqrt 2 * Real.sqrt t := by
    rw [show 8 * t = 4 * 2 * t by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), show Real.sqrt 4 = 2 by norm_num]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  calc (|x k| / (2 * t)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
        (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))))
      ≤ (‖x‖ / (2 * t)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
        (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          gcongr
    _ = ((‖x‖ / Real.sqrt (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
        ((Real.sqrt (8 * t) / (2 * t)) * 2 ^ (3 / 2 : ℝ)) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          rw [hpow]
          have hs : Real.sqrt (8 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hs, ht.ne']
    _ ≤ 1 * ((Real.sqrt (8 * t) / (2 * t)) * 2 ^ (3 / 2 : ℝ)) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          gcongr
    _ ≤ (4 / Real.sqrt t) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hsqrt8]
          have hst : Real.sqrt t > 0 := Real.sqrt_pos.mpr ht
          have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
          have hfrac : 2 * Real.sqrt 2 * Real.sqrt t / (2 * t) = Real.sqrt 2 / Real.sqrt t := by
            calc 2 * Real.sqrt 2 * Real.sqrt t / (2 * t)
                = 2 * Real.sqrt 2 * Real.sqrt t / (2 * (Real.sqrt t * Real.sqrt t)) := by
                    rw [← ht_eq]
              _ = Real.sqrt 2 / Real.sqrt t := by field_simp [hst.ne']
          rw [hfrac]
          have hprod : Real.sqrt 2 * (2 : ℝ) ^ (3 / 2 : ℝ) = 4 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
            norm_num
          rw [div_mul_eq_mul_div, hprod]

/-- Gaussian tail dominance for the Laplacian: `|heatKernelLap t x| ≤ (12 / t) * heatKernel (2*t) x`. -/
lemma abs_heatKernelLap_le {t : ℝ} (ht : 0 < t) (x : R3) :
    |heatKernelLap t x| ≤ (12 / t) * heatKernel (2 * t) x := by
  rw [heatKernelLap, heatKernel_of_pos ht, heatKernel_of_pos (by linarith)]
  have hexp_split : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
      Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : |‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)| ≤ ‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t) := by
    calc |‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)|
        ≤ |‖x‖ ^ 2 / (4 * t ^ 2)| + |3 / (2 * t)| := abs_sub _ _
      _ = ‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t) := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have h2 : (‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 7 / (2 * t) := by
    have hu := mul_exp_neg_le_one (show 0 ≤ ‖x‖ ^ 2 / (8 * t) by positivity)
    have he1 : Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hsplit : ‖x‖ ^ 2 / (4 * t ^ 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
        (2 / t) * ((‖x‖ ^ 2 / (8 * t)) * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by
      rw [neg_div]; field_simp [ht.ne']; ring
    rw [add_mul, hsplit]
    have hfirst : (2 / t) * (‖x‖ ^ 2 / (8 * t) * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) ≤ 2 / t := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / t)
      linarith
    have hsecond : 3 / (2 * t) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 3 / (2 * t) := by
      have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 3 / (2 * t))
      linarith
    have hsum : 2 / t + 3 / (2 * t) = 7 / (2 * t) := by field_simp [ht.ne']; ring
    linarith
  have hpow : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
      2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) := by
    have h2' : 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) := by ring
    conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    norm_num
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  rw [abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t))),
    hexp_split, hpow]
  calc |‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)| *
        (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))))
      ≤ (‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t)) *
        (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))))) := by gcongr
    _ = ((‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
        2 ^ (3 / 2 : ℝ) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by ring
    _ ≤ (7 / (2 * t)) * 3 *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          gcongr
    _ ≤ (12 / t) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 7 / (2 * t) * 3 = 21 / (2 * t) := by ring
          rw [this, div_le_div_iff₀ (by positivity) ht]
          linarith

/-- Differentiating the semigroup identity `∫ p_a(x - w) p_s(w - z) dw = p_{a+s}(x - z)` in `s`
gives `∫ p_a(x - w) Δp_b(w - z) dw = Δp_{a+b}(x - z)`. -/
theorem integral_heatKernel_mul_lap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : R3) :
    ∫ w : R3, heatKernel a (x - w) * heatKernelLap b (w - z) = heatKernelLap (a + b) (x - z) := by
  have h1 : HasDerivAt (fun s : ℝ => ∫ w : R3, heatKernel a (x - w) * heatKernel s (w - z))
      (∫ w : R3, heatKernel a (x - w) * heatKernelLap b (w - z)) b := by
    let bound : R3 → ℝ := fun w => heatKernel a (x - w) * ((12 / (b / 2)) * (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)))
    have hbound_int : Integrable bound := by
      have hmp := Measure.measurePreserving_sub_left (volume : Measure R3) x
      exact (hmp.integrable_comp_of_integrable (integrable_heatKernel ha)).mul_const _
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball b (b / 2))
      (F := fun s w => heatKernel a (x - w) * heatKernel s (w - z))
      (F' := fun s w => heatKernel a (x - w) * heatKernelLap s (w - z))
      (x₀ := b) (bound := bound)
      (Metric.ball_mem_nhds b (half_pos hb))
      (Filter.Eventually.of_forall fun s =>
        ((continuous_heatKernel_right a).comp (continuous_const.sub continuous_id) |>.mul
          ((continuous_heatKernel_right s).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (by
        have hbd : ∀ w : R3, ‖heatKernel a (x - w) * heatKernel b (w - z)‖ ≤
            heatKernel a (x - w) * (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)),
            heatKernel_of_pos hb]
          have hle1 : Real.exp (-‖w - z‖ ^ 2 / (4 * b)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          calc heatKernel a (x - w) * ((4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖w - z‖ ^ 2 / (4 * b)))
              ≤ heatKernel a (x - w) * ((4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) * 1) := by
                have := heatKernel_nonneg a (x - w)
                gcongr
            _ = heatKernel a (x - w) * (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
        have hmp := Measure.measurePreserving_sub_left (volume : Measure R3) x
        exact Integrable.mono' ((hmp.integrable_comp_of_integrable (integrable_heatKernel ha)).mul_const _)
          ((continuous_heatKernel_right a).comp (continuous_const.sub continuous_id) |>.mul
            ((continuous_heatKernel_right b).comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          (Filter.Eventually.of_forall hbd))
      (by
        have hcont : Continuous (fun w : R3 => heatKernel a (x - w) * heatKernelLap b (w - z)) := by
          unfold heatKernelLap
          exact ((continuous_heatKernel_right a).comp (continuous_const.sub continuous_id)).mul
            (((((continuous_id.sub continuous_const).norm.pow 2).div_const _).sub continuous_const).mul
              ((continuous_heatKernel_right b).comp (continuous_id.sub continuous_const)))
        exact hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_lo : b / 2 < s := by linarith [(abs_lt.mp hs).1]
        have hs_pos : 0 < s := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg a (x - w))]
        refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _)
        calc |heatKernelLap s (w - z)|
            ≤ (12 / s) * heatKernel (2 * s) (w - z) := abs_heatKernelLap_le hs_pos (w - z)
          _ ≤ (12 / (b / 2)) * (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by
              rw [heatKernel_of_pos (by linarith)]
              have h1 : 12 / s ≤ 12 / (b / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos hb) hs_lo.le
              have h2 : (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity)
                  (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
              have h3 : Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
              have h23 : (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s))) ≤
                  (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by
                calc (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s)))
                    ≤ (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
                  _ ≤ (4 * Real.pi * b) ^ (-(3 / 2 : ℝ)) := by linarith
              exact mul_le_mul h1 h23 (by positivity) (by positivity))
      hbound_int
      (Filter.Eventually.of_forall fun w s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_pos : 0 < s := by linarith [(abs_lt.mp hs).1]
        exact (hasDerivAt_heatKernel_time hs_pos (w - z)).const_mul (heatKernel a (x - w)))
    exact hdiff.2
  have h2 : HasDerivAt (fun s : ℝ => ∫ w : R3, heatKernel a (x - w) * heatKernel s (w - z))
      (heatKernelLap (a + b) (x - z)) b := by
    have heq : (fun s : ℝ => ∫ w : R3, heatKernel a (x - w) * heatKernel s (w - z)) =ᶠ[nhds b]
        (fun s : ℝ => heatKernel (a + s) (x - z)) := by
      filter_upwards [eventually_gt_nhds hb] with s hs
      have hcomm : (fun w : R3 => heatKernel a (x - w) * heatKernel s (w - z)) =
          (fun w : R3 => heatKernel a (x - w) * heatKernel s (z - w)) := by
        ext w; exact congrArg (heatKernel a (x - w) * ·) (heatKernel_sub_comm s w z)
      rw [hcomm, integral_heatKernel_semigroup ha hs x z]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    exact (hasDerivAt_heatKernel_time (add_pos ha hb) (x - z)).comp_const_add a b
  exact h1.unique h2

/-! ### Part 2: 1D and 3D Integration by Parts -/

/-- 1D integration by parts on `ℝ`: if `u, v` are differentiable everywhere, `u·v'` and `u'·v`
are integrable, and `u(x) v(x) → 0` as `|x| → ∞`, then `∫ u v' = -∫ u' v`. -/
lemma integral_mul_deriv_eq_neg_1D {u u' v v' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (h1 : Integrable (fun x => u x * v' x)) (h2 : Integrable (fun x => u' x * v x))
    (htop : Filter.Tendsto (fun x => u x * v x) Filter.atTop (nhds 0))
    (hbot : Filter.Tendsto (fun x => u x * v x) Filter.atBot (nhds 0)) :
    ∫ x : ℝ, u x * v' x = -∫ x : ℝ, u' x * v x := by
  have hsum : Integrable (fun x => u' x * v x + u x * v' x) := h2.add h1
  have h0 : ∫ x : ℝ, (u' x * v x + u x * v' x) = 0 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => u t * v t) (u' x * v x + u x * v' x) x :=
      fun x => (hu x).mul (hv x)
    have htend1 : Filter.Tendsto (fun M : ℝ => ∫ x in (-M)..M, (u' x * v x + u x * v' x))
        Filter.atTop (nhds (∫ x : ℝ, (u' x * v x + u x * v' x))) :=
      intervalIntegral_tendsto_integral hsum Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
    have htend2 : Filter.Tendsto (fun M : ℝ => ∫ x in (-M)..M, (u' x * v x + u x * v' x))
        Filter.atTop (nhds 0) := by
      have heq : ∀ M : ℝ, ∫ x in (-M)..M, (u' x * v x + u x * v' x) = u M * v M - u (-M) * v (-M) := by
        intro M
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          hsum.intervalIntegrable
      simp_rw [heq]
      simpa using htop.sub (hbot.comp Filter.tendsto_neg_atTop_atBot)
    exact tendsto_nhds_unique htend1 htend2
  rw [integral_add h2 h1] at h0
  linarith

/-- Coordinate-wise Fubini slicing of `R3` along axis `k : Fin 3`. -/
lemma integral_R3_slice (k : Fin 3) {f : R3 → ℝ} (hf : Integrable f) :
    ∫ x : R3, f x =
      ∫ y : Fin 2 → ℝ, ∫ s : ℝ, f (WithLp.toLp 2 (k.insertNth s y)) := by
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  let e : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k)
  have he_mp : MeasurePreserving e (volume : Measure R3)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    hmp2.comp hmp1
  have h1 : ∫ x : R3, f x =
      ∫ p : ℝ × (Fin 2 → ℝ), f (e.symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    rw [← he_mp.integral_comp' (g := fun p => f (e.symm p))]
    simp
  have hint_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    he_mp.symm.integrable_comp_of_integrable hf
  rw [h1, integral_prod_symm _ hint_p]
  rfl

/-- 3D integration by parts in coordinate `k : Fin 3`. -/
lemma integral_R3_ibp_coord (k : Fin 3) {u u' v v' : R3 → ℝ}
    (hu : ∀ x, HasDerivAt (fun s : ℝ => u (x + s • eVec k)) (u' x) 0)
    (hv : ∀ x, HasDerivAt (fun s : ℝ => v (x + s • eVec k)) (v' x) 0)
    (h1 : Integrable (fun x => u x * v' x)) (h2 : Integrable (fun x => u' x * v x))
    (hdecay : ∀ x : R3,
      Filter.Tendsto (fun s : ℝ => u (x + s • eVec k) * v (x + s • eVec k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun s : ℝ => u (x + s • eVec k) * v (x + s • eVec k)) Filter.atBot (nhds 0)) :
    ∫ x : R3, u x * v' x = -∫ x : R3, u' x * v x := by
  rw [integral_R3_slice k h1, integral_R3_slice k h2, ← integral_neg]
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
  let e : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k)
  have he_mp : MeasurePreserving e (volume : Measure R3)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    hmp2.comp hmp1
  have h1p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => u (e.symm p) * v' (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    he_mp.symm.integrable_comp_of_integrable h1
  have h2p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => u' (e.symm p) * v (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    he_mp.symm.integrable_comp_of_integrable h2
  have hae1 : ∀ᵐ y : Fin 2 → ℝ ∂(volume : Measure (Fin 2 → ℝ)),
      Integrable (fun s : ℝ => u (WithLp.toLp 2 (k.insertNth s y)) *
        v' (WithLp.toLp 2 (k.insertNth s y))) := h1p.prod_left_ae
  have hae2 : ∀ᵐ y : Fin 2 → ℝ ∂(volume : Measure (Fin 2 → ℝ)),
      Integrable (fun s : ℝ => u' (WithLp.toLp 2 (k.insertNth s y)) *
        v (WithLp.toLp 2 (k.insertNth s y))) := h2p.prod_left_ae
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae2] with y hy1 hy2
  let x₀ : R3 := WithLp.toLp 2 (k.insertNth 0 y)
  have hline : ∀ s : ℝ, WithLp.toLp 2 (k.insertNth s y) = x₀ + s • eVec k := fun s => by
    ext j
    simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte, mul_zero, add_zero]
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp
  have hu_s : ∀ s : ℝ, HasDerivAt (fun t => u (WithLp.toLp 2 (k.insertNth t y)))
      (u' (WithLp.toLp 2 (k.insertNth s y))) s := fun s => by
    have hshift : (fun t => u (WithLp.toLp 2 (k.insertNth t y))) =
        (fun t => u (WithLp.toLp 2 (k.insertNth s y) + (t - s) • eVec k)) := by
      ext t; congr 1
      rw [hline t, hline s, add_assoc, ← add_smul]
      congr 2; ring
    rw [hshift]
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    have h0 : s - s = 0 := sub_self s
    have hu0 := hu (WithLp.toLp 2 (k.insertNth s y))
    rw [← h0] at hu0
    have hc := HasDerivAt.comp (h := fun t : ℝ => t - s) s hu0 hsub
    rw [mul_one] at hc
    exact hc
  have hv_s : ∀ s : ℝ, HasDerivAt (fun t => v (WithLp.toLp 2 (k.insertNth t y)))
      (v' (WithLp.toLp 2 (k.insertNth s y))) s := fun s => by
    have hshift : (fun t => v (WithLp.toLp 2 (k.insertNth t y))) =
        (fun t => v (WithLp.toLp 2 (k.insertNth s y) + (t - s) • eVec k)) := by
      ext t; congr 1
      rw [hline t, hline s, add_assoc, ← add_smul]
      congr 2; ring
    rw [hshift]
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    have h0 : s - s = 0 := sub_self s
    have hv0 := hv (WithLp.toLp 2 (k.insertNth s y))
    rw [← h0] at hv0
    have hc := HasDerivAt.comp (h := fun t : ℝ => t - s) s hv0 hsub
    rw [mul_one] at hc
    exact hc
  have hdec := hdecay x₀
  simp_rw [← hline] at hdec
  exact integral_mul_deriv_eq_neg_1D hu_s hv_s hy1 hy2 hdec.1 hdec.2

/-! ### Part 3: Heat-Smoothed Test Functions and Energy Dissipation -/

/-- Heat smoothing of a function `f : R3 → ℝ`: `(p_s * f)(x) = ∫ p_s(x - z) f(z) dz`. -/
noncomputable def heatSmooth (s : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∫ z : R3, heatKernel s (x - z) * f z

/-- Partial derivative `∂_k (p_s * f)(x) = ∫ ∂_k p_s(x - z) f(z) dz`. -/
noncomputable def heatSmoothGrad (s : ℝ) (f : R3 → ℝ) (x : R3) (k : Fin 3) : ℝ :=
  ∫ z : R3, heatKernelGrad s (x - z) k * f z

/-- Laplacian `Δ (p_s * f)(x) = ∫ Δ p_s(x - z) f(z) dz`. -/
noncomputable def heatSmoothLap (s : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∫ z : R3, heatKernelLap s (x - z) * f z

/-- `C¹` gradient norm squared in `R3`: `‖fderiv ℝ f x‖² = ∑_k (fderiv ℝ f x (e_k))²`. -/
lemma fderiv_norm_sq_eq_sum_coords {f : R3 → ℝ} {x : R3} :
    ‖fderiv ℝ f x‖ ^ 2 = ∑ k : Fin 3, (fderiv ℝ f x (eVec k)) ^ 2 := by
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ f x)
  have hv_norm : ‖fderiv ℝ f x‖ = ‖v‖ := by
    simp [v]
  rw [hv_norm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hcoord : fderiv ℝ f x (eVec k) = v k := by
    have h1 : fderiv ℝ f x (eVec k) = ⟪v, eVec k⟫ := by
      have := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ R3) (fderiv ℝ f x)
      have h2 := congrArg (fun L : R3 →L[ℝ] ℝ => L (eVec k)) this
      simp [v]
    rw [h1, eVec, EuclideanSpace.inner_single_right]
    simp
  rw [hcoord]

/-- For a bounded compactly supported continuous `f`, `p_s * f` is bounded and decays like a Gaussian,
uniformly for `s ∈ [s₀, s₁]`. -/
lemma abs_heatSmooth_le_gaussian {f : R3 → ℝ} (hf : Continuous f) {M S : ℝ} (_hM : 0 ≤ M) (hS : 0 < S)
    (hsupp : ∀ z : R3, S < ‖z‖ → f z = 0) (hbd : ∀ z : R3, |f z| ≤ M)
    {s : ℝ} (hs : 0 < s) (x : R3) :
    |heatSmooth s f x| ≤ M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) *
      ((4 / 3 : ℝ) * Real.pi * S ^ 3) * Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)) := by
  unfold heatSmooth
  have hvol : (volume (Metric.closedBall (0 : R3) S)).toReal = (4 / 3 : ℝ) * Real.pi * S ^ 3 := by
    rw [EuclideanSpace.volume_closedBall (ι := Fin 3) 0 S]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hG, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS.le,
      ENNReal.toReal_ofReal (by positivity)]
    have hpi3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt Real.pi_pos.le]
    rw [hpi3]
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq_ne]
  have hpt : ∀ z : R3, ‖heatKernel s (x - z) * f z‖ ≤
      (Metric.closedBall (0 : R3) S).indicator
        (fun _ => M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s))) z := by
    intro z
    by_cases hz : ‖z‖ ≤ S
    · have hmem : z ∈ Metric.closedBall (0 : R3) S := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _),
        heatKernel_of_pos hs]
      have hdist : max 0 (‖x‖ - S) ≤ ‖x - z‖ := by
        rw [max_le_iff]
        exact ⟨norm_nonneg _, by linarith [norm_sub_norm_le x z]⟩
      have hexp : Real.exp (-‖x - z‖ ^ 2 / (4 * s)) ≤ Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right
          ((sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr hdist) (by positivity)
      calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * |f z|
          ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)) * M := by
            gcongr; exact hbd z
        _ = M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)) := by ring
    · push Not at hz
      have hmem : z ∉ Metric.closedBall (0 : R3) S := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hmem, hsupp z hz, mul_zero, norm_zero]
  have hint_ind : Integrable ((Metric.closedBall (0 : R3) S).indicator
      (fun _ => M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)))) :=
    (integrableOn_const (by
      rw [EuclideanSpace.volume_closedBall]
      exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top).ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hint_f : Integrable (fun z : R3 => heatKernel s (x - z) * f z) :=
    Integrable.mono' hint_ind
      (((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  calc |∫ z : R3, heatKernel s (x - z) * f z|
      ≤ ∫ z : R3, ‖heatKernel s (x - z) * f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : R3, (Metric.closedBall (0 : R3) S).indicator
          (fun _ => M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s))) z :=
        integral_mono hint_f.norm hint_ind hpt
    _ = M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * ((4 / 3 : ℝ) * Real.pi * S ^ 3) *
        Real.exp (-(max 0 (‖x‖ - S)) ^ 2 / (4 * s)) := by
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          Measure.real_def, hvol, smul_eq_mul]
        ring

private lemma measurePreserving_shear :
    MeasurePreserving (fun p : R3 × R3 => (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  let e : R3 × R3 ≃ᵐ R3 × R3 :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun q => (q.1 + q.2, q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  change MeasurePreserving e (volume.prod volume) (volume.prod volume)
  refine ⟨e.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply e.measurable hA, Measure.prod_apply_symm (e.measurable hA),
    Measure.prod_apply_symm hA]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x : R3 => (x, y)) ⁻¹' (e ⁻¹' A) =
      (fun x : R3 => x + (-y)) ⁻¹' ((fun u : R3 => (u, y)) ⁻¹' A) := by
    ext x; simp [e, sub_eq_add_neg]
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure R3) (-y)).measure_preimage
    ((measurable_id.prodMk measurable_const) hA).nullMeasurableSet

/-- For bounded compactly supported continuous `f` and `s > 0`, `heatSmooth s f` is in `L¹ ∩ L²`
and decays to `0` at infinity, along with its spatial gradient and Laplacian. -/
lemma integrable_heatSmooth {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) : Integrable (heatSmooth s f) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hprod : Integrable (fun p : R3 × R3 => heatKernel s (p.1 - p.2) * f p.2)
      (volume.prod volume) :=
    measurePreserving_shear.integrable_comp_of_integrable ((integrable_heatKernel hs).mul_prod hf_int)
  exact hprod.integral_prod_left

lemma integrable_heatSmoothGrad {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (k : Fin 3) : Integrable (fun x => heatSmoothGrad s f x k) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hk_int : Integrable (fun y : R3 => heatKernelGrad s y k) := by
    refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * s)).const_mul (4 / Real.sqrt s))
      (by
        unfold heatKernelGrad
        exact ((((EuclideanSpace.proj k).continuous.div_const _).neg).mul
          (continuous_heatKernel_right s)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact abs_heatKernelGrad_le hs y k)
  have hprod : Integrable (fun p : R3 × R3 => heatKernelGrad s (p.1 - p.2) k * f p.2)
      (volume.prod volume) :=
    measurePreserving_shear.integrable_comp_of_integrable (hk_int.mul_prod hf_int)
  exact hprod.integral_prod_left

lemma integrable_heatSmoothLap {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) : Integrable (heatSmoothLap s f) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hk_int : Integrable (heatKernelLap s) := by
    refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * s)).const_mul (12 / s))
      (by
        unfold heatKernelLap
        exact (((continuous_norm.pow 2).div_const _).sub continuous_const).mul
          (continuous_heatKernel_right s) |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact abs_heatKernelLap_le hs y)
  have hprod : Integrable (fun p : R3 × R3 => heatKernelLap s (p.1 - p.2) * f p.2)
      (volume.prod volume) :=
    measurePreserving_shear.integrable_comp_of_integrable (hk_int.mul_prod hf_int)
  exact hprod.integral_prod_left

/-! ### Part 4: Energy Dissipation and Sharp `Ḣ⁻¹` Upper Bound (Direction 1) -/

/-- Any continuous compactly supported `f : R3 → ℝ` is bounded and supported in some `closedBall 0 S`. -/
lemma exists_bound_support_of_compact {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f) :
    ∃ S : ℝ, 0 < S ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ z : R3, S < ‖z‖ → f z = 0) ∧ (∀ z : R3, |f z| ≤ M) := by
  obtain ⟨S₀, hS₀⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
  let S : ℝ := max S₀ 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ z : R3, S < ‖z‖ → f z = 0 := fun z hz => by
    by_contra hne
    have hmem : z ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
    have hball : z ∈ Metric.closedBall (0 : R3) S₀ := hS₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have : S₀ ≤ S := le_max_left _ _
    linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R3) S).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨S, hS, max M₀ 0, le_max_right _ _, hsupp, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ S
  · have hmem : z ∈ Metric.closedBall (0 : R3) S := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1 : |f z| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ z hmem
    exact le_trans h1 (le_max_left _ _)
  · push Not at hz
    rw [hsupp z hz, abs_zero]
    exact le_max_right _ _

lemma continuous_heatKernelGrad_right (t : ℝ) (k : Fin 3) :
    Continuous (fun x : R3 => heatKernelGrad t x k) := by
  unfold heatKernelGrad
  exact ((((EuclideanSpace.proj k).continuous.div_const _).neg).mul (continuous_heatKernel_right t))

lemma continuous_heatKernelLap_right (t : ℝ) : Continuous (heatKernelLap t) := by
  unfold heatKernelLap
  exact (((continuous_norm.pow 2).div_const _).sub continuous_const).mul (continuous_heatKernel_right t)

lemma abs_heatSmooth_le {f : R3 → ℝ} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z : R3, |f z| ≤ M) {s : ℝ} (hs : 0 < s) (x : R3) :
    |heatSmooth s f x| ≤ M := by
  unfold heatSmooth
  have hk_int : Integrable (fun z : R3 => heatKernel s (x - z)) :=
    (integrable_heatKernel hs).comp_sub_left x
  have hcont : Continuous (fun z : R3 => heatKernel s (x - z) * f z) :=
    ((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul hf
  have hpt : ∀ z : R3, ‖heatKernel s (x - z) * f z‖ ≤ heatKernel s (x - z) * M := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hbd z) (heatKernel_nonneg _ _)
  have hint : Integrable (fun z : R3 => heatKernel s (x - z) * f z) :=
    Integrable.mono' (hk_int.mul_const M) hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  calc |∫ z : R3, heatKernel s (x - z) * f z|
      ≤ ∫ z : R3, ‖heatKernel s (x - z) * f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : R3, heatKernel s (x - z) * M := integral_mono hint.norm (hk_int.mul_const M) hpt
    _ = (∫ z : R3, heatKernel s (x - z)) * M := integral_mul_const _ _
    _ = 1 * M := by
        rw [integral_sub_left_eq_self (heatKernel s) (volume : Measure R3) x, integral_heatKernel hs]
    _ = M := one_mul M

lemma abs_heatSmoothGrad_le {f : R3 → ℝ} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z : R3, |f z| ≤ M) {s : ℝ} (hs : 0 < s) (x : R3) (k : Fin 3) :
    |heatSmoothGrad s f x k| ≤ (4 / Real.sqrt s) * M := by
  unfold heatSmoothGrad
  have hs2 : 0 < 2 * s := by linarith
  have hk_int : Integrable (fun z : R3 => heatKernel (2 * s) (x - z)) :=
    (integrable_heatKernel hs2).comp_sub_left x
  have hcont : Continuous (fun z : R3 => heatKernelGrad s (x - z) k * f z) :=
    ((continuous_heatKernelGrad_right s k).comp (continuous_const.sub continuous_id)).mul hf
  have hpt : ∀ z : R3, ‖heatKernelGrad s (x - z) k * f z‖ ≤
      ((4 / Real.sqrt s) * M) * heatKernel (2 * s) (x - z) := fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    calc |heatKernelGrad s (x - z) k| * |f z|
        ≤ ((4 / Real.sqrt s) * heatKernel (2 * s) (x - z)) * M :=
          mul_le_mul (abs_heatKernelGrad_le hs (x - z) k) (hbd z) (abs_nonneg _)
            (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
      _ = ((4 / Real.sqrt s) * M) * heatKernel (2 * s) (x - z) := by ring
  have hint : Integrable (fun z : R3 => heatKernelGrad s (x - z) k * f z) :=
    Integrable.mono' (hk_int.const_mul _) hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  calc |∫ z : R3, heatKernelGrad s (x - z) k * f z|
      ≤ ∫ z : R3, ‖heatKernelGrad s (x - z) k * f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : R3, ((4 / Real.sqrt s) * M) * heatKernel (2 * s) (x - z) :=
        integral_mono hint.norm (hk_int.const_mul _) hpt
    _ = ((4 / Real.sqrt s) * M) * ∫ z : R3, heatKernel (2 * s) (x - z) := integral_const_mul _ _
    _ = (4 / Real.sqrt s) * M := by
        rw [integral_sub_left_eq_self (heatKernel (2 * s)) (volume : Measure R3) x,
          integral_heatKernel hs2, mul_one]

lemma abs_heatSmoothLap_le {f : R3 → ℝ} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z : R3, |f z| ≤ M) {s : ℝ} (hs : 0 < s) (x : R3) :
    |heatSmoothLap s f x| ≤ (12 / s) * M := by
  unfold heatSmoothLap
  have hs2 : 0 < 2 * s := by linarith
  have hk_int : Integrable (fun z : R3 => heatKernel (2 * s) (x - z)) :=
    (integrable_heatKernel hs2).comp_sub_left x
  have hcont : Continuous (fun z : R3 => heatKernelLap s (x - z) * f z) :=
    ((continuous_heatKernelLap_right s).comp (continuous_const.sub continuous_id)).mul hf
  have hpt : ∀ z : R3, ‖heatKernelLap s (x - z) * f z‖ ≤
      ((12 / s) * M) * heatKernel (2 * s) (x - z) := fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    calc |heatKernelLap s (x - z)| * |f z|
        ≤ ((12 / s) * heatKernel (2 * s) (x - z)) * M :=
          mul_le_mul (abs_heatKernelLap_le hs (x - z)) (hbd z) (abs_nonneg _)
            (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
      _ = ((12 / s) * M) * heatKernel (2 * s) (x - z) := by ring
  have hint : Integrable (fun z : R3 => heatKernelLap s (x - z) * f z) :=
    Integrable.mono' (hk_int.const_mul _) hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  calc |∫ z : R3, heatKernelLap s (x - z) * f z|
      ≤ ∫ z : R3, ‖heatKernelLap s (x - z) * f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : R3, ((12 / s) * M) * heatKernel (2 * s) (x - z) :=
        integral_mono hint.norm (hk_int.const_mul _) hpt
    _ = ((12 / s) * M) * ∫ z : R3, heatKernel (2 * s) (x - z) := integral_const_mul _ _
    _ = (12 / s) * M := by
        rw [integral_sub_left_eq_self (heatKernel (2 * s)) (volume : Measure R3) x,
          integral_heatKernel hs2, mul_one]

lemma continuous_heatSmooth {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) : Continuous (heatSmooth s f) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  refine continuous_of_dominated (bound := fun z => (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z|) ?_ ?_ ?_ ?_
  · intro x
    exact (((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
    have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * |f z|
        ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
      _ = (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one]
  · exact hf_int.abs.const_mul _
  · refine Filter.Eventually.of_forall fun z => ?_
    exact ((continuous_heatKernel_right s).comp (continuous_id.sub continuous_const)).mul continuous_const

lemma continuous_heatSmoothGrad {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (k : Fin 3) : Continuous (fun x => heatSmoothGrad s f x k) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  refine continuous_of_dominated
    (bound := fun z => (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * |f z|) ?_ ?_ ?_ ?_
  · intro x
    exact (((continuous_heatKernelGrad_right s k).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_heatKernelGrad_le hs (x - z) k
    rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h1
    have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have h2 : |heatKernelGrad s (x - z) k| ≤ (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
      calc |heatKernelGrad s (x - z) k|
          ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s)))) := h1
        _ ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
        _ = (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · exact hf_int.abs.const_mul _
  · refine Filter.Eventually.of_forall fun z => ?_
    exact ((continuous_heatKernelGrad_right s k).comp (continuous_id.sub continuous_const)).mul continuous_const

lemma continuous_heatSmoothLap {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) : Continuous (heatSmoothLap s f) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  refine continuous_of_dominated
    (bound := fun z => (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * |f z|) ?_ ?_ ?_ ?_
  · intro x
    exact (((continuous_heatKernelLap_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_heatKernelLap_le hs (x - z)
    rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h1
    have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have h2 : |heatKernelLap s (x - z)| ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
      calc |heatKernelLap s (x - z)|
          ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s)))) := h1
        _ ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
        _ = (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  · exact hf_int.abs.const_mul _
  · refine Filter.Eventually.of_forall fun z => ?_
    exact ((continuous_heatKernelLap_right s).comp (continuous_id.sub continuous_const)).mul continuous_const

/-- `heatSmooth s f` decays to `0` along every coordinate line as `t → ±∞`. -/
lemma tendsto_heatSmooth_line_zero {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (x : R3) (k : Fin 3) :
    Filter.Tendsto (fun t : ℝ => heatSmooth s f (x + t • eVec k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t : ℝ => heatSmooth s f (x + t • eVec k)) Filter.atBot (nhds 0) := by
  obtain ⟨S, hS, M, hM, hsupp, hbd⟩ := exists_bound_support_of_compact hf hcomp
  let C : ℝ := M * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * ((4 / 3 : ℝ) * Real.pi * S ^ 3)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnorm_ge : ∀ t : ℝ, |t| - ‖x‖ ≤ ‖x + t • eVec k‖ := fun t => by
    have h1 := norm_sub_norm_le (t • eVec k) (-x)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs] at h1
    have hek : ‖eVec k‖ = 1 := by simp [eVec]
    rw [hek, mul_one] at h1
    exact h1
  have hbound : ∀ t : ℝ, |heatSmooth s f (x + t • eVec k)| ≤
      C * Real.exp (-(max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s)) := fun t => by
    have h1 := abs_heatSmooth_le_gaussian hf hM hS hsupp hbd hs (x + t • eVec k)
    have hmax : max 0 (|t| - (‖x‖ + S)) ≤ max 0 (‖x + t • eVec k‖ - S) :=
      max_le_max_left 0 (by linarith [hnorm_ge t])
    have hexp : Real.exp (-(max 0 (‖x + t • eVec k‖ - S)) ^ 2 / (4 * s)) ≤
        Real.exp (-(max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right
        ((sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).mpr hmax) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp hC)
  have h_tendsto : ∀ {l : Filter ℝ}, Filter.Tendsto (fun t : ℝ => |t|) l Filter.atTop →
      Filter.Tendsto (fun t : ℝ => heatSmooth s f (x + t • eVec k)) l (nhds 0) := by
    intro l hl
    have h1 : Filter.Tendsto (fun t : ℝ => max 0 (|t| - (‖x‖ + S))) l Filter.atTop :=
      Filter.tendsto_atTop_mono (fun t => le_max_right _ _)
        (Filter.Tendsto.atTop_add hl tendsto_const_nhds)
    have h2 : Filter.Tendsto (fun t : ℝ => (max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s)) l Filter.atTop :=
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1).atTop_div_const (by positivity)
    have h3 : Filter.Tendsto (fun t : ℝ => Real.exp (-(max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s))) l (nhds 0) := by
      have hneg : Filter.Tendsto (fun t : ℝ => -((max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s))) l Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp h2
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-((max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s)))) l (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa [neg_div] using hexp
    have h4 : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(max 0 (|t| - (‖x‖ + S))) ^ 2 / (4 * s))) l (nhds 0) := by
      simpa using h3.const_mul C
    exact squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact hbound t) h4
  exact ⟨h_tendsto (Filter.tendsto_atTop_mono le_abs_self Filter.tendsto_id),
    h_tendsto (Filter.tendsto_atTop_mono neg_le_abs Filter.tendsto_neg_atBot_atTop)⟩

private lemma vec_shift_coord (x z : R3) (k : Fin 3) (r t : ℝ) :
    (x + t • eVec k) - z = (x + r • eVec k - z) + (t - r) • eVec k := by
  have h1 : t • eVec k = r • eVec k + (t - r) • eVec k := by
    rw [← add_smul, add_sub_cancel]
  rw [h1, ← add_assoc, add_sub_right_comm]

private lemma hasDerivAt_heatKernel_coord_at {s : ℝ} (hs : 0 < s) (x z : R3) (k : Fin 3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => heatKernel s ((x + t • eVec k) - z))
      (heatKernelGrad s ((x + r • eVec k) - z) k) r := by
  have hshift : (fun t : ℝ => heatKernel s ((x + t • eVec k) - z)) =
      fun t => heatKernel s ((x + r • eVec k - z) + (t - r) • eVec k) := by
    ext t; exact congrArg (heatKernel s) (vec_shift_coord x z k r t)
  rw [hshift]
  have hk0 := hasDerivAt_heatKernel_coord hs (x + r • eVec k - z) k
  have h0 : r - r = 0 := sub_self r
  rw [← h0] at hk0
  exact hk0.comp_sub_const r r

private lemma hasDerivAt_heatKernelGrad_coord_at {s : ℝ} (hs : 0 < s) (x z : R3) (k : Fin 3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => heatKernelGrad s ((x + t • eVec k) - z) k)
      ((((x + r • eVec k - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
        heatKernel s (x + r • eVec k - z)) r := by
  have hshift : (fun t : ℝ => heatKernelGrad s ((x + t • eVec k) - z) k) =
      fun t => heatKernelGrad s ((x + r • eVec k - z) + (t - r) • eVec k) k := by
    ext t; exact congrArg (fun u => heatKernelGrad s u k) (vec_shift_coord x z k r t)
  rw [hshift]
  have hk0 := hasDerivAt_heatKernelGrad_coord hs (x + r • eVec k - z) k
  have h0 : r - r = 0 := sub_self r
  rw [← h0] at hk0
  exact hk0.comp_sub_const r r

lemma hasDerivAt_heatSmooth_coord {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (x : R3) (k : Fin 3) :
    HasDerivAt (fun r : ℝ => heatSmooth s f (x + r • eVec k)) (heatSmoothGrad s f x k) 0 := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  let bound : R3 → ℝ := fun z => (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * |f z|
  have hbound_int : Integrable bound := hf_int.abs.const_mul _
  have hF_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun z : R3 => heatKernel s ((x + r • eVec k) - z) * f z) volume := fun r =>
    (((continuous_heatKernel_right s).comp
      ((continuous_const (y := x + r • eVec k)).sub continuous_id)).mul hf).aestronglyMeasurable
  have hF'_meas :
      AEStronglyMeasurable (fun z : R3 => heatKernelGrad s ((x + (0 : ℝ) • eVec k) - z) k * f z) volume :=
    (((continuous_heatKernelGrad_right s k).comp
      ((continuous_const (y := x + (0 : ℝ) • eVec k)).sub continuous_id)).mul hf).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball (0 : ℝ) 1)
    (F := fun r z => heatKernel s ((x + r • eVec k) - z) * f z)
    (F' := fun r z => heatKernelGrad s ((x + r • eVec k) - z) k * f z)
    (x₀ := 0) (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF_meas)
    (by
      refine Integrable.mono' (hf_int.abs.const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ))))
        (hF_meas 0)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
          have hle1 : Real.exp (-‖x + (0 : ℝ) • eVec k - z‖ ^ 2 / (4 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x + (0 : ℝ) • eVec k - z‖ ^ 2 / (4 * s)) * |f z|
              ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
            _ = (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one]))
    hF'_meas
    (Filter.Eventually.of_forall fun z r _ => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_heatKernelGrad_le hs (x + r • eVec k - z) k
      rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h1
      have hle1 : Real.exp (-‖x + r • eVec k - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : |heatKernelGrad s (x + r • eVec k - z) k| ≤
          (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
        calc |heatKernelGrad s (x + r • eVec k - z) k|
            ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-‖x + r • eVec k - z‖ ^ 2 / (4 * (2 * s)))) := h1
          _ ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
          _ = (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    hbound_int
    (Filter.Eventually.of_forall fun z r _ => (hasDerivAt_heatKernel_coord_at hs x z k r).mul_const (f z))
  have hres := hdiff.2
  have h0eq : (∫ z : R3, heatKernelGrad s ((x + (0 : ℝ) • eVec k) - z) k * f z) =
      heatSmoothGrad s f x k := by
    unfold heatSmoothGrad
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact congrArg (fun u => heatKernelGrad s u k * f z) (by rw [zero_smul, add_zero])
  rw [h0eq] at hres
  exact hres

lemma hasDerivAt_heatSmoothGrad_coord {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (x : R3) (k : Fin 3) :
    HasDerivAt (fun r : ℝ => heatSmoothGrad s f (x + r • eVec k) k)
      (∫ z : R3, (((x - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (x - z) * f z) 0 := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have h2nd_bound : ∀ u : R3,
      |(((u k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s u)| ≤
        (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := fun u => by
    have hxk : (u k) ^ 2 ≤ ‖u‖ ^ 2 := by
      have h1 : |u k| ≤ ‖u‖ := by
        calc |u k| = ‖u k‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖u‖ := PiLp.norm_apply_le u k
      rw [← sq_abs (u k)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
    rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
    have hexp_split : Real.exp (-‖u‖ ^ 2 / (4 * s)) =
        Real.exp (-‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have htri : |(u k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ ‖u‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
      calc |(u k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)|
          ≤ |(u k) ^ 2 / (4 * s ^ 2)| + |1 / (2 * s)| := abs_sub _ _
        _ = (u k) ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
            rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        _ ≤ ‖u‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
            have ha : (u k) ^ 2 / (4 * s ^ 2) ≤ ‖u‖ ^ 2 / (4 * s ^ 2) :=
              div_le_div_of_nonneg_right hxk (by positivity)
            have hb : 1 / (2 * s) ≤ 3 / (2 * s) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
            linarith
    have hpow : (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) =
        2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
      have h2' : 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) := by ring
      conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
      rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      norm_num
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
    have h2 : (‖u‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤ 7 / (2 * s) := by
      have hu := mul_exp_neg_le_one (show 0 ≤ ‖u‖ ^ 2 / (8 * s) by positivity)
      have he1 : Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have hsplit : ‖u‖ ^ 2 / (4 * s ^ 2) * Real.exp (-‖u‖ ^ 2 / (8 * s)) =
          (2 / s) * ((‖u‖ ^ 2 / (8 * s)) * Real.exp (-(‖u‖ ^ 2 / (8 * s)))) := by
        rw [neg_div]; field_simp [hs.ne']; ring
      rw [add_mul, hsplit]
      have hfirst : (2 / s) * (‖u‖ ^ 2 / (8 * s) * Real.exp (-(‖u‖ ^ 2 / (8 * s)))) ≤ 2 / s := by
        have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / s); linarith
      have hsecond : 3 / (2 * s) * Real.exp (-‖u‖ ^ 2 / (8 * s)) ≤ 3 / (2 * s) := by
        have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 3 / (2 * s)); linarith
      have hsum : 2 / s + 3 / (2 * s) = 7 / (2 * s) := by field_simp [hs.ne']; ring
      linarith
    have he2 : Real.exp (-‖u‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    rw [hexp_split, hpow]
    calc |(u k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| *
          (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
            (Real.exp (-‖u‖ ^ 2 / (8 * s)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * s)))))
        ≤ (‖u‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) *
          (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
            (Real.exp (-‖u‖ ^ 2 / (8 * s)) * 1)) := by gcongr
      _ = ((‖u‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖u‖ ^ 2 / (8 * s))) *
          2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ (7 / (2 * s)) * 3 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 7 / (2 * s) * 3 = 21 / (2 * s) := by ring
          rw [this, div_le_div_iff₀ (by positivity) hs]; linarith
  let bound : R3 → ℝ := fun z => (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * |f z|
  have hbound_int : Integrable bound := hf_int.abs.const_mul _
  have hcont_2nd : Continuous (fun z : R3 =>
      ((((x + (0 : ℝ) • eVec k - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
        heatKernel s (x + (0 : ℝ) • eVec k - z)) * f z) := by
    have hcoord : Continuous (fun z : R3 => (x + (0 : ℝ) • eVec k - z) k) :=
      (EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id)
    exact ((((hcoord.pow 2).div_const _).sub continuous_const).mul
      ((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id))).mul hf
  have hF_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun z : R3 => heatKernelGrad s ((x + r • eVec k) - z) k * f z) volume := fun r =>
    (((continuous_heatKernelGrad_right s k).comp
      ((continuous_const (y := x + r • eVec k)).sub continuous_id)).mul hf).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball (0 : ℝ) 1)
    (F := fun r z => heatKernelGrad s ((x + r • eVec k) - z) k * f z)
    (F' := fun r z => (((x + r • eVec k - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
      heatKernel s (x + r • eVec k - z) * f z)
    (x₀ := 0) (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF_meas)
    (by
      refine Integrable.mono' (hf_int.abs.const_mul ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))))
        (hF_meas 0)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := abs_heatKernelGrad_le hs (x + (0 : ℝ) • eVec k - z) k
          rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h1
          have hle1 : Real.exp (-‖x + (0 : ℝ) • eVec k - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          have h2 : |heatKernelGrad s (x + (0 : ℝ) • eVec k - z) k| ≤
              (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
            calc |heatKernelGrad s (x + (0 : ℝ) • eVec k - z) k|
                ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                    Real.exp (-‖x + (0 : ℝ) • eVec k - z‖ ^ 2 / (4 * (2 * s)))) := h1
              _ ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
              _ = (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
    hcont_2nd.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z r _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (h2nd_bound (x + r • eVec k - z)) (abs_nonneg _))
    hbound_int
    (Filter.Eventually.of_forall fun z r _ => (hasDerivAt_heatKernelGrad_coord_at hs x z k r).mul_const (f z))
  have hres := hdiff.2
  have h0eq : (∫ z : R3, (((x + (0 : ℝ) • eVec k - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
      heatKernel s (x + (0 : ℝ) • eVec k - z) * f z) =
      ∫ z : R3, (((x - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (x - z) * f z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hxz : x + (0 : ℝ) • eVec k - z = x - z := by rw [zero_smul, add_zero]
    rw [hxz]
  rw [h0eq] at hres
  exact hres

lemma hasDerivAt_heatSmooth_time {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (x : R3) :
    HasDerivAt (fun r : ℝ => heatSmooth r f x) (heatSmoothLap s f x) s := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  let bound : R3 → ℝ := fun z => (12 / (s / 2)) * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z|
  have hbound_int : Integrable bound := hf_int.abs.const_mul _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s (s / 2))
    (F := fun r z => heatKernel r (x - z) * f z)
    (F' := fun r z => heatKernelLap r (x - z) * f z)
    (x₀ := s) (bound := bound)
    (Metric.ball_mem_nhds s (half_pos hs))
    (Filter.Eventually.of_forall fun r =>
      (((continuous_heatKernel_right r).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable)
    (by
      refine Integrable.mono' (hf_int.abs.const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ))))
        (((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
          have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * |f z|
              ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
            _ = (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one]))
    (((continuous_heatKernelLap_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z r hr => by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hr_lo : s / 2 < r := by linarith [(abs_lt.mp hr).1]
      have hr_pos : 0 < r := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |heatKernelLap r (x - z)|
          ≤ (12 / r) * heatKernel (2 * r) (x - z) := abs_heatKernelLap_le hr_pos (x - z)
        _ ≤ (12 / (s / 2)) * (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) := by
            rw [heatKernel_of_pos (by linarith)]
            have h1 : 12 / r ≤ 12 / (s / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos hs) hr_lo.le
            have h2 : (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
            have h3 : Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * r))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have h23 : (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * r))) ≤
                (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) := by
              calc (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * r)))
                  ≤ (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
                _ ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) := by linarith
            exact mul_le_mul h1 h23 (by positivity) (by positivity))
    hbound_int
    (Filter.Eventually.of_forall fun z r hr => by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hr_pos : 0 < r := by linarith [(abs_lt.mp hr).1]
      exact (hasDerivAt_heatKernel_time hr_pos (x - z)).mul_const (f z))
  exact hdiff.2

/-- Dirichlet energy `E(s) = ∫ |∇ (p_s * f)|² dw`. -/
noncomputable def gradEnergy (s : ℝ) (f : R3 → ℝ) : ℝ :=
  ∫ w : R3, ∑ k : Fin 3, (heatSmoothGrad s f w k) ^ 2

lemma gradEnergy_nonneg (s : ℝ) (f : R3 → ℝ) : 0 ≤ gradEnergy s f :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- 3D integration by parts: `∫ (p_s * f) Δ(p_s * f) = -∫ |∇(p_s * f)|²`. -/
lemma integral_heatSmooth_mul_lap {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    ∫ w : R3, heatSmooth s f w * heatSmoothLap s f w = -gradEnergy s f := by
  obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf hcomp
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  let v2 : Fin 3 → R3 → ℝ := fun k w =>
    ∫ z : R3, (((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (w - z) * f z
  have hsum_v2 : ∀ w : R3, ∑ k : Fin 3, v2 k w = heatSmoothLap s f w := fun w => by
    dsimp only [v2]
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun z : R3 => (((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
          heatKernel s (w - z) * f z) := fun k _ => by
      have hcoord : Continuous (fun z : R3 => (w - z) k) :=
        (EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id)
      have hcont : Continuous (fun z : R3 => (((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) *
          heatKernel s (w - z) * f z) :=
        ((((hcoord.pow 2).div_const _).sub continuous_const).mul
          ((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id))).mul hf
      refine Integrable.mono' (hf_int.abs.const_mul ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have hle_lap := abs_heatKernelLap_le hs (w - z)
          -- use direct bound via ‖w - z‖²
          have hxk : ((w - z) k) ^ 2 ≤ ‖w - z‖ ^ 2 := by
            have h1 : |(w - z) k| ≤ ‖w - z‖ := by
              calc |(w - z) k| = ‖(w - z) k‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖w - z‖ := PiLp.norm_apply_le (w - z) k
            rw [← sq_abs ((w - z) k)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
          have hpt : |(((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s (w - z)| ≤
              (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
            have hexp_split : Real.exp (-‖w - z‖ ^ 2 / (4 * s)) =
                Real.exp (-‖w - z‖ ^ 2 / (8 * s)) * Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s))) := by
              rw [← Real.exp_add]; congr 1; ring
            have htri : |((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤
                ‖w - z‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
              calc |((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)|
                  ≤ |((w - z) k) ^ 2 / (4 * s ^ 2)| + |1 / (2 * s)| := abs_sub _ _
                _ = ((w - z) k) ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
                    rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
                _ ≤ ‖w - z‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
                    have ha := div_le_div_of_nonneg_right hxk (show 0 ≤ 4 * s ^ 2 by positivity)
                    have hb : 1 / (2 * s) ≤ 3 / (2 * s) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
                    linarith
            have hpow : (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) =
                2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
              have h2' : 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) := by ring
              conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
              rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
            have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
              have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
              nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
            have h2 : (‖w - z‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖w - z‖ ^ 2 / (8 * s)) ≤ 7 / (2 * s) := by
              have hu := mul_exp_neg_le_one (show 0 ≤ ‖w - z‖ ^ 2 / (8 * s) by positivity)
              have he1 : Real.exp (-‖w - z‖ ^ 2 / (8 * s)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
              have hsplit : ‖w - z‖ ^ 2 / (4 * s ^ 2) * Real.exp (-‖w - z‖ ^ 2 / (8 * s)) =
                  (2 / s) * ((‖w - z‖ ^ 2 / (8 * s)) * Real.exp (-(‖w - z‖ ^ 2 / (8 * s)))) := by
                rw [neg_div]; field_simp [hs.ne']; ring
              rw [add_mul, hsplit]
              have hfirst : (2 / s) * (‖w - z‖ ^ 2 / (8 * s) * Real.exp (-(‖w - z‖ ^ 2 / (8 * s)))) ≤ 2 / s := by
                have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / s); linarith
              have hsecond : 3 / (2 * s) * Real.exp (-‖w - z‖ ^ 2 / (8 * s)) ≤ 3 / (2 * s) := by
                have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 3 / (2 * s)); linarith
              have hsum : 2 / s + 3 / (2 * s) = 7 / (2 * s) := by field_simp [hs.ne']; ring
              linarith
            have he2 : Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            rw [hexp_split, hpow]
            calc |((w - z) k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| *
                  (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                    (Real.exp (-‖w - z‖ ^ 2 / (8 * s)) * Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s)))))
                ≤ (‖w - z‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) *
                  (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                    (Real.exp (-‖w - z‖ ^ 2 / (8 * s)) * 1)) := by gcongr
              _ = ((‖w - z‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖w - z‖ ^ 2 / (8 * s))) *
                  2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by ring
              _ ≤ (7 / (2 * s)) * 3 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by gcongr
              _ ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have : 7 / (2 * s) * 3 = 21 / (2 * s) := by ring
                  rw [this, div_le_div_iff₀ (by positivity) hs]; linarith
          exact mul_le_mul_of_nonneg_right hpt (abs_nonneg _))
    rw [← integral_finsetSum _ hint_k]
    unfold heatSmoothLap
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← Finset.sum_mul, sum_heatKernel_second_deriv]
  have hint_v2 : ∀ k : Fin 3, Integrable (fun w : R3 => heatSmooth s f w * v2 k w) := fun k => by
    have hk_int : Integrable (fun y : R3 => (((y k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s y)) := by
      have hcont : Continuous (fun y : R3 => (((y k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernel s y)) :=
        (((((EuclideanSpace.proj k).continuous.pow 2).div_const _).sub continuous_const).mul
          (continuous_heatKernel_right s))
      refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * s)).const_mul (12 / s))
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]
          have hxk : (y k) ^ 2 ≤ ‖y‖ ^ 2 := by
            have h1 : |y k| ≤ ‖y‖ := by
              calc |y k| = ‖y k‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖y‖ := PiLp.norm_apply_le y k
            rw [← sq_abs (y k)]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
          rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs,
            heatKernel_of_pos (by linarith : 0 < 2 * s)]
          have hexp_split : Real.exp (-‖y‖ ^ 2 / (4 * s)) =
              Real.exp (-‖y‖ ^ 2 / (8 * s)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s))) := by
            rw [← Real.exp_add]; congr 1; ring
          have htri : |(y k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ ‖y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
            calc |(y k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)|
                ≤ |(y k) ^ 2 / (4 * s ^ 2)| + |1 / (2 * s)| := abs_sub _ _
              _ = (y k) ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
                  rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
              _ ≤ ‖y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s) := by
                  have ha := div_le_div_of_nonneg_right hxk (show 0 ≤ 4 * s ^ 2 by positivity)
                  have hb : 1 / (2 * s) ≤ 3 / (2 * s) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
                  linarith
          have hpow : (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) =
              2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
            have h2' : 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) := by ring
            conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
            rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
          have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
            have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
          have h2 : (‖y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖y‖ ^ 2 / (8 * s)) ≤ 7 / (2 * s) := by
            have hu := mul_exp_neg_le_one (show 0 ≤ ‖y‖ ^ 2 / (8 * s) by positivity)
            have he1 : Real.exp (-‖y‖ ^ 2 / (8 * s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have hsplit : ‖y‖ ^ 2 / (4 * s ^ 2) * Real.exp (-‖y‖ ^ 2 / (8 * s)) =
                (2 / s) * ((‖y‖ ^ 2 / (8 * s)) * Real.exp (-(‖y‖ ^ 2 / (8 * s)))) := by
              rw [neg_div]; field_simp [hs.ne']; ring
            rw [add_mul, hsplit]
            have hfirst : (2 / s) * (‖y‖ ^ 2 / (8 * s) * Real.exp (-(‖y‖ ^ 2 / (8 * s)))) ≤ 2 / s := by
              have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / s); linarith
            have hsecond : 3 / (2 * s) * Real.exp (-‖y‖ ^ 2 / (8 * s)) ≤ 3 / (2 * s) := by
              have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 3 / (2 * s)); linarith
            have hsum : 2 / s + 3 / (2 * s) = 7 / (2 * s) := by field_simp [hs.ne']; ring
            linarith
          rw [hexp_split, hpow]
          calc |(y k) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| *
                (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                  (Real.exp (-‖y‖ ^ 2 / (8 * s)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s)))))
              ≤ (‖y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) *
                (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                  (Real.exp (-‖y‖ ^ 2 / (8 * s)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s))))) := by gcongr
            _ = ((‖y‖ ^ 2 / (4 * s ^ 2) + 3 / (2 * s)) * Real.exp (-‖y‖ ^ 2 / (8 * s))) *
                2 ^ (3 / 2 : ℝ) *
                ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s)))) := by ring
            _ ≤ (7 / (2 * s)) * 3 *
                ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s)))) := by gcongr
            _ ≤ (12 / s) *
                ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖y‖ ^ 2 / (4 * (2 * s)))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have : 7 / (2 * s) * 3 = 21 / (2 * s) := by ring
                rw [this, div_le_div_iff₀ (by positivity) hs]; linarith)
    have hv2_int : Integrable (v2 k) :=
      (measurePreserving_shear.integrable_comp_of_integrable (hk_int.mul_prod hf_int)).integral_prod_left
    refine Integrable.mono' (hv2_int.norm.const_mul M)
      ((continuous_heatSmooth hf hcomp hs).aestronglyMeasurable.mul hv2_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_eq_abs (heatSmooth s f w)]
        exact mul_le_mul_of_nonneg_right (abs_heatSmooth_le hf hM hbd hs w) (norm_nonneg _))
  have hint_g2 : ∀ k : Fin 3, Integrable (fun w : R3 => (heatSmoothGrad s f w k) ^ 2) := fun k => by
    refine Integrable.mono' ((integrable_heatSmoothGrad hf hcomp hs k).norm.const_mul ((4 / Real.sqrt s) * M))
      ((continuous_heatSmoothGrad hf hcomp hs k).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, sq, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_heatSmoothGrad_le hf hM hbd hs w k) (abs_nonneg _))
  have h1 : ∫ w : R3, heatSmooth s f w * heatSmoothLap s f w =
      ∑ k : Fin 3, ∫ w : R3, heatSmooth s f w * v2 k w := by
    have hrew : (fun w : R3 => heatSmooth s f w * heatSmoothLap s f w) =
        fun w => ∑ k : Fin 3, heatSmooth s f w * v2 k w := by
      ext w; rw [← Finset.mul_sum, hsum_v2 w]
    rw [hrew, integral_finsetSum _ fun k _ => hint_v2 k]
  have hibp : ∀ k : Fin 3, ∫ w : R3, heatSmooth s f w * v2 k w =
      -∫ w : R3, (heatSmoothGrad s f w k) ^ 2 := fun k => by
    have hsq_int : Integrable (fun w : R3 => heatSmoothGrad s f w k * heatSmoothGrad s f w k) := by
      simpa [sq] using hint_g2 k
    have hdec : ∀ x : R3,
        Filter.Tendsto (fun t : ℝ => heatSmooth s f (x + t • eVec k) * heatSmoothGrad s f (x + t • eVec k) k)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t : ℝ => heatSmooth s f (x + t • eVec k) * heatSmoothGrad s f (x + t • eVec k) k)
          Filter.atBot (nhds 0) := fun x => by
      have h0 := tendsto_heatSmooth_line_zero hf hcomp hs x k
      have hbd_line : ∀ t : ℝ, ‖heatSmooth s f (x + t • eVec k) * heatSmoothGrad s f (x + t • eVec k) k‖ ≤
          |heatSmooth s f (x + t • eVec k)| * ((4 / Real.sqrt s) * M) := fun t => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_heatSmoothGrad_le hf hM hbd hs _ k) (abs_nonneg _)
      have htop : Filter.Tendsto (fun t : ℝ => |heatSmooth s f (x + t • eVec k)| * ((4 / Real.sqrt s) * M))
          Filter.atTop (nhds 0) := by simpa using (h0.1.abs).mul_const ((4 / Real.sqrt s) * M)
      have hbot : Filter.Tendsto (fun t : ℝ => |heatSmooth s f (x + t • eVec k)| * ((4 / Real.sqrt s) * M))
          Filter.atBot (nhds 0) := by simpa using (h0.2.abs).mul_const ((4 / Real.sqrt s) * M)
      exact ⟨squeeze_zero_norm hbd_line htop, squeeze_zero_norm hbd_line hbot⟩
    have hres := integral_R3_ibp_coord k
      (fun x => hasDerivAt_heatSmooth_coord hf hcomp hs x k)
      (fun x => hasDerivAt_heatSmoothGrad_coord hf hcomp hs x k)
      (hint_v2 k) hsq_int hdec
    simpa [sq] using hres
  rw [h1]
  simp_rw [hibp, Finset.sum_neg_distrib]
  unfold gradEnergy
  rw [integral_finsetSum _ fun k _ => hint_g2 k]

/-- Time derivative of `heatKernelLap`: `∂_t Δ p_t(x) = Δ² p_t(x)`. -/
noncomputable def heatKernelBiLap (t : ℝ) (x : R3) : ℝ :=
  ((-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2) *
    heatKernel t x

lemma hasDerivAt_heatKernelLap_time {t : ℝ} (ht : 0 < t) (x : R3) :
    HasDerivAt (fun s : ℝ => heatKernelLap s x) (heatKernelBiLap t x) t := by
  unfold heatKernelLap
  have h1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 / (4 * s ^ 2)) (-‖x‖ ^ 2 / (2 * t ^ 3)) t := by
    have ha : HasDerivAt (fun s : ℝ => 4 * s ^ 2) (8 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 4 using 1; ring
    have hd := (hasDerivAt_const t (‖x‖ ^ 2)).div ha (by positivity)
    convert hd using 1; field_simp [ht.ne']; ring
  have h2 : HasDerivAt (fun s : ℝ => 3 / (2 * s)) (-3 / (2 * t ^ 2)) t := by
    have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hd := (hasDerivAt_const t (3 : ℝ)).div ha (by positivity)
    convert hd using 1; field_simp [ht.ne']; ring
  have hpoly : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 / (4 * s ^ 2) - 3 / (2 * s))
      (-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)) t := by
    convert h1.fun_sub h2 using 1; ring
  have hprod := hpoly.mul (hasDerivAt_heatKernel_time ht x)
  convert hprod using 1
  unfold heatKernelBiLap heatKernelLap
  ring

lemma abs_heatKernelBiLap_le {t : ℝ} (ht : 0 < t) (x : R3) :
    |heatKernelBiLap t x| ≤ (150 / t ^ 2) * heatKernel (2 * t) x := by
  rw [heatKernelBiLap, heatKernel_of_pos ht, heatKernel_of_pos (by linarith)]
  have hexp_split : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
      Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hu1 := mul_exp_neg_le_one (show 0 ≤ ‖x‖ ^ 2 / (8 * t) by positivity)
  have hu2 := sq_mul_exp_neg_le_four (show 0 ≤ ‖x‖ ^ 2 / (8 * t) by positivity)
  have he1 : Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have htri : |(-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2| ≤
      ‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) + 2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2)) := by
    have hsq : (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2 ≤
        2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2)) := by
      have h0 : 0 ≤ (‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t)) ^ 2 := sq_nonneg _
      have halg : 2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2)) -
          (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2 =
          (‖x‖ ^ 2 / (4 * t ^ 2) + 3 / (2 * t)) ^ 2 := by ring
      linarith
    calc |(-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2|
        ≤ |-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)| + |(‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2| := abs_add_le _ _
      _ ≤ (|-‖x‖ ^ 2 / (2 * t ^ 3)| + |3 / (2 * t ^ 2)|) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2 := by
            have habs : |(‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2| =
                (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2 :=
              abs_of_nonneg (sq_nonneg _)
            rw [habs]
            exact add_le_add (abs_add_le _ _) le_rfl
      _ = ‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2 := by
            rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      _ ≤ ‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) + 2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2)) := by linarith
  have hpoly_exp : (‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) +
      2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2))) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 42 / t ^ 2 := by
    have ha : ‖x‖ ^ 2 / (2 * t ^ 3) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 4 / t ^ 2 := by
      have hsp : ‖x‖ ^ 2 / (2 * t ^ 3) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
          (4 / t ^ 2) * (‖x‖ ^ 2 / (8 * t) * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by
        rw [neg_div]; field_simp [ht.ne']; ring
      rw [hsp]
      have := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 4 / t ^ 2 by positivity); linarith
    have hb : 2 * (‖x‖ ^ 4 / (16 * t ^ 4)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 32 / t ^ 2 := by
      have hsp : 2 * (‖x‖ ^ 4 / (16 * t ^ 4)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
          (8 / t ^ 2) * ((‖x‖ ^ 2 / (8 * t)) ^ 2 * Real.exp (-(‖x‖ ^ 2 / (8 * t)))) := by
        rw [neg_div]; field_simp [ht.ne']; ring
      rw [hsp]
      have h32 : 8 / t ^ 2 * 4 = 32 / t ^ 2 := by ring
      have := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 8 / t ^ 2 by positivity)
      linarith
    have hc : (3 / (2 * t ^ 2) + 2 * (9 / (4 * t ^ 2))) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 6 / t ^ 2 := by
      have hsum : 3 / (2 * t ^ 2) + 2 * (9 / (4 * t ^ 2)) = 6 / t ^ 2 := by field_simp [ht.ne']; ring
      rw [hsum]
      have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 6 / t ^ 2 by positivity); linarith
    have htot : (‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) +
        2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2))) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
        ‖x‖ ^ 2 / (2 * t ^ 3) * Real.exp (-‖x‖ ^ 2 / (8 * t)) +
        2 * (‖x‖ ^ 4 / (16 * t ^ 4)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) +
        (3 / (2 * t ^ 2) + 2 * (9 / (4 * t ^ 2))) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by ring
    have h42 : 4 / t ^ 2 + 32 / t ^ 2 + 6 / t ^ 2 = 42 / t ^ 2 := by field_simp [ht.ne']; ring
    linarith
  have hpow : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
      2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) := by
    have h2' : 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) := by ring
    conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  rw [abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * t))),
    hexp_split, hpow]
  calc |(-‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2)) + (‖x‖ ^ 2 / (4 * t ^ 2) - 3 / (2 * t)) ^ 2| *
        (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))))
      ≤ (‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) + 2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2))) *
        (2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t))))) := by gcongr
    _ = ((‖x‖ ^ 2 / (2 * t ^ 3) + 3 / (2 * t ^ 2) + 2 * (‖x‖ ^ 4 / (16 * t ^ 4) + 9 / (4 * t ^ 2))) *
          Real.exp (-‖x‖ ^ 2 / (8 * t))) * 2 ^ (3 / 2 : ℝ) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by ring
    _ ≤ (42 / t ^ 2) * 3 *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by gcongr
    _ ≤ (150 / t ^ 2) *
        ((4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (2 * t)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h126 : 42 / t ^ 2 * 3 = 126 / t ^ 2 := by ring
        rw [h126]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Differentiating `∫ p_s(x - w) Δ p_b(w - z) dw = Δ p_{s+b}(x - z)` in `s` gives
`∫ Δ p_a(x - w) Δ p_b(w - z) dw = Δ² p_{a+b}(x - z)`. -/
theorem integral_heatKernelLap_mul_lap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x z : R3) :
    ∫ w : R3, heatKernelLap a (x - w) * heatKernelLap b (w - z) =
      heatKernelBiLap (a + b) (x - z) := by
  have h1 : HasDerivAt (fun s : ℝ => ∫ w : R3, heatKernel s (x - w) * heatKernelLap b (w - z))
      (∫ w : R3, heatKernelLap a (x - w) * heatKernelLap b (w - z)) a := by
    let bound : R3 → ℝ := fun w => ((12 / (a / 2)) * (4 * Real.pi * a) ^ (-(3 / 2 : ℝ))) * |heatKernelLap b (w - z)|
    have hlap_b_int : Integrable (fun w : R3 => heatKernelLap b (w - z)) := by
      have hk_int : Integrable (heatKernelLap b) := by
        refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * b)).const_mul (12 / b))
          (continuous_heatKernelLap_right b).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_heatKernelLap_le hb y)
      exact hk_int.comp_sub_right z
    have hbound_int : Integrable bound := hlap_b_int.abs.const_mul _
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball a (a / 2))
      (F := fun s w => heatKernel s (x - w) * heatKernelLap b (w - z))
      (F' := fun s w => heatKernelLap s (x - w) * heatKernelLap b (w - z))
      (x₀ := a) (bound := bound)
      (Metric.ball_mem_nhds a (half_pos ha))
      (Filter.Eventually.of_forall fun s =>
        (((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul
          ((continuous_heatKernelLap_right b).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (by
        refine Integrable.mono' (hlap_b_int.abs.const_mul ((4 * Real.pi * a) ^ (-(3 / 2 : ℝ))))
          (((continuous_heatKernel_right a).comp (continuous_const.sub continuous_id)).mul
            ((continuous_heatKernelLap_right b).comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos ha]
            have hle1 : Real.exp (-‖x - w‖ ^ 2 / (4 * a)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            calc (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - w‖ ^ 2 / (4 * a)) * |heatKernelLap b (w - z)|
                ≤ (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) * 1 * |heatKernelLap b (w - z)| := by gcongr
              _ = (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) * |heatKernelLap b (w - z)| := by rw [mul_one]))
      (((continuous_heatKernelLap_right a).comp (continuous_const.sub continuous_id)).mul
        ((continuous_heatKernelLap_right b).comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_lo : a / 2 < s := by linarith [(abs_lt.mp hs).1]
        have hs_pos : 0 < s := by linarith
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |heatKernelLap s (x - w)|
            ≤ (12 / s) * heatKernel (2 * s) (x - w) := abs_heatKernelLap_le hs_pos (x - w)
          _ ≤ (12 / (a / 2)) * (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) := by
              rw [heatKernel_of_pos (by linarith)]
              have h1 : 12 / s ≤ 12 / (a / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos ha) hs_lo.le
              have h2 : (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity)
                  (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
              have h3 : Real.exp (-‖x - w‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
              have h23 : (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - w‖ ^ 2 / (4 * (2 * s))) ≤
                  (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) := by
                calc (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - w‖ ^ 2 / (4 * (2 * s)))
                    ≤ (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1 := by gcongr
                  _ ≤ (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) := by linarith
              exact mul_le_mul h1 h23 (by positivity) (by positivity))
      hbound_int
      (Filter.Eventually.of_forall fun w s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_pos : 0 < s := by linarith [(abs_lt.mp hs).1]
        exact (hasDerivAt_heatKernel_time hs_pos (x - w)).mul_const (heatKernelLap b (w - z)))
    exact hdiff.2
  have h2 : HasDerivAt (fun s : ℝ => ∫ w : R3, heatKernel s (x - w) * heatKernelLap b (w - z))
      (heatKernelBiLap (a + b) (x - z)) a := by
    have heq : (fun s : ℝ => ∫ w : R3, heatKernel s (x - w) * heatKernelLap b (w - z)) =ᶠ[nhds a]
        (fun s : ℝ => heatKernelLap (s + b) (x - z)) := by
      filter_upwards [eventually_gt_nhds ha] with s hs
      exact integral_heatKernel_mul_lap hs hb x z
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    exact (hasDerivAt_heatKernelLap_time (add_pos ha hb) (x - z)).comp_add_const a b
  exact h1.unique h2

/-- Double-integral formula for `gradEnergy s f`. -/
lemma gradEnergy_eq_double {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    gradEnergy s f = -(∫ z₁ : R3, ∫ z₂ : R3, f z₁ * f z₂ * heatKernelLap (2 * s) (z₁ - z₂)) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hk_lap_int : Integrable (heatKernelLap s) := by
    refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * s)).const_mul (12 / s))
      (continuous_heatKernelLap_right s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_heatKernelLap_le hs y)
  have h3_int : Integrable (fun q : R3 × (R3 × R3) =>
      (heatKernel s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2))
      (volume.prod (volume.prod volume)) := by
    have hcont : Continuous (fun q : R3 × (R3 × R3) =>
        (heatKernel s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)) :=
      (((continuous_heatKernel_right s).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        (hf.comp (continuous_fst.comp continuous_snd))).mul
        (((continuous_heatKernelLap_right s).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).mul
          (hf.comp (continuous_snd.comp continuous_snd)))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ q : R3 × (R3 × R3),
        ‖(heatKernel s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)‖ₑ ≤
        ENNReal.ofReal ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
          (ENNReal.ofReal (heatKernel s (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) := by
      intro q
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (heatKernel_nonneg _ _)]
      have h1 := abs_heatKernelLap_le hs (q.1 - q.2.2)
      rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h1
      have hle1 : Real.exp (-‖q.1 - q.2.2‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : |heatKernelLap s (q.1 - q.2.2)| ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
        calc |heatKernelLap s (q.1 - q.2.2)|
            ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖q.1 - q.2.2‖ ^ 2 / (4 * (2 * s)))) := h1
          _ ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
          _ = (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
      have hprod_le : heatKernel s (q.1 - q.2.1) * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|) ≤
          ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
            (heatKernel s (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|) := by
        have hnn : 0 ≤ heatKernel s (q.1 - q.2.1) * |f q.2.1| * |f q.2.2| :=
          mul_nonneg (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)) (abs_nonneg _)
        calc heatKernel s (q.1 - q.2.1) * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|)
            = |heatKernelLap s (q.1 - q.2.2)| * (heatKernel s (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|) := by ring
          _ ≤ ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
                (heatKernel s (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|) := mul_le_mul_of_nonneg_right h2 hnn
      calc ENNReal.ofReal (heatKernel s (q.1 - q.2.1) * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|))
          ≤ ENNReal.ofReal (((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (heatKernel s (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|)) := ENNReal.ofReal_le_ofReal hprod_le
        _ = ENNReal.ofReal ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (ENNReal.ofReal (heatKernel s (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)),
              ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    have hm_dom : Measurable (fun q : R3 × (R3 × R3) =>
        ENNReal.ofReal (heatKernel s (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) :=
      ((ENNReal.measurable_ofReal.comp
        ((continuous_heatKernel_right s).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable).mul
        (ENNReal.measurable_ofReal.comp (hf.abs.comp (continuous_fst.comp continuous_snd)).measurable)).mul
        (ENNReal.measurable_ofReal.comp (hf.abs.comp (continuous_snd.comp continuous_snd)).measurable)
    calc ∫⁻ q : R3 × (R3 × R3),
          ‖(heatKernel s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)‖ₑ
          ∂(volume.prod (volume.prod volume))
        ≤ ∫⁻ q : R3 × (R3 × R3),
            ENNReal.ofReal ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (ENNReal.ofReal (heatKernel s (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|)
            ∂(volume.prod (volume.prod volume)) := lintegral_mono hpt
      _ = ENNReal.ofReal ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
            ∫⁻ q : R3 × (R3 × R3),
              ENNReal.ofReal (heatKernel s (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|
            ∂(volume.prod (volume.prod volume)) := lintegral_const_mul _ hm_dom
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [lintegral_prod_symm _ hm_dom.aemeasurable]
          have hinner : ∀ p : R3 × R3,
              ∫⁻ w : R3, ENNReal.ofReal (heatKernel s (w - p.1)) * ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| =
              ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| := fun p => by
            have hmul : ∀ w : R3,
                ENNReal.ofReal (heatKernel s (w - p.1)) * ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| =
                (ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2|) * ENNReal.ofReal (heatKernel s (w - p.1)) :=
              fun _ => by ring
            simp_rw [hmul]
            have hmw : Measurable (fun w : R3 => ENNReal.ofReal (heatKernel s (w - p.1))) :=
              ENNReal.measurable_ofReal.comp ((continuous_heatKernel_right s).comp (continuous_id.sub continuous_const)).measurable
            rw [lintegral_const_mul _ hmw]
            have hint1 : ∫⁻ w : R3, ENNReal.ofReal (heatKernel s (w - p.1)) = 1 := by
              rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel hs).comp_sub_right p.1)
                (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
                integral_sub_right_eq_self (heatKernel s) p.1, integral_heatKernel hs, ENNReal.ofReal_one]
            rw [hint1, mul_one]
          simp_rw [hinner]
          have hm_f : Measurable (fun z : R3 => ENNReal.ofReal |f z|) :=
            ENNReal.measurable_ofReal.comp hf.abs.measurable
          have hm2 : AEMeasurable (fun p : R3 × R3 => ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2|)
              (volume.prod volume) := ((hm_f.comp measurable_fst).mul (hm_f.comp measurable_snd)).aemeasurable
          rw [lintegral_prod _ hm2]
          have hfi : ∫⁻ z : R3, ENNReal.ofReal |f z| < ⊤ := by
            have h2 := hf_int.2
            rw [HasFiniteIntegral] at h2
            simpa only [Real.eNorm_eq_ofReal_abs] using h2
          simp_rw [lintegral_const_mul _ hm_f]
          rw [lintegral_mul_const _ hm_f]
          exact ENNReal.mul_lt_top hfi hfi
  have hswap : ∫ w : R3, ∫ p : R3 × R3,
      (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) ∂(volume.prod volume) =
      ∫ p : R3 × R3, (∫ w : R3,
      (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2)) ∂(volume.prod volume) := by
    rw [← integral_prod _ h3_int, integral_prod_symm _ h3_int]
  have hlhs : ∫ w : R3, heatSmooth s f w * heatSmoothLap s f w =
      ∫ w : R3, ∫ p : R3 × R3,
        (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) ∂(volume.prod volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have h1 : Integrable (fun z : R3 => heatKernel s (w - z) * f z) :=
      Integrable.mono' (hf_int.abs.const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ))))
        (((continuous_heatKernel_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
          have hle1 : Real.exp (-‖w - z‖ ^ 2 / (4 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖w - z‖ ^ 2 / (4 * s)) * |f z|
              ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
            _ = (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one])
    have h2 : Integrable (fun z : R3 => heatKernelLap s (w - z) * f z) :=
      Integrable.mono' (hf_int.abs.const_mul ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))))
        (((continuous_heatKernelLap_right s).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have ha := abs_heatKernelLap_le hs (w - z)
          rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at ha
          have hle1 : Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          have hb : |heatKernelLap s (w - z)| ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
            calc |heatKernelLap s (w - z)|
                ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖w - z‖ ^ 2 / (4 * (2 * s)))) := ha
              _ ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
              _ = (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
          exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    dsimp only
    unfold heatSmooth heatSmoothLap
    rw [← integral_prod_mul (f := fun z => heatKernel s (w - z) * f z)
      (g := fun z => heatKernelLap s (w - z) * f z)]
  have hrhs : ∫ p : R3 × R3, (∫ w : R3, (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2))
      ∂(volume.prod volume) =
      ∫ z₁ : R3, ∫ z₂ : R3, f z₁ * f z₂ * heatKernelLap (2 * s) (z₁ - z₂) := by
    have hinner : ∀ p : R3 × R3,
        ∫ w : R3, (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) =
        f p.1 * f p.2 * heatKernelLap (2 * s) (p.1 - p.2) := fun p => by
      have hrew : (fun w : R3 => (heatKernel s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2)) =
          fun w => (f p.1 * f p.2) * (heatKernel s (p.1 - w) * heatKernelLap s (w - p.2)) := by
        ext w
        rw [heatKernel_sub_comm s w p.1]
        ring
      rw [hrew, integral_const_mul, integral_heatKernel_mul_lap hs hs p.1 p.2, two_mul]
    simp_rw [hinner]
    have hp_int : Integrable (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelLap (2 * s) (p.1 - p.2))
        (volume.prod volume) := by
      have h1 := h3_int.integral_prod_right
      simpa only [hinner] using h1
    exact integral_prod _ hp_int
  have hibp := integral_heatSmooth_mul_lap hf hcomp hs
  rw [hlhs, hswap, hrhs] at hibp
  linarith

/-- Double-integral formula for `∫ (Δ (p_s * f))² dw`. -/
lemma integral_heatSmoothLap_sq_eq_double {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) :
    ∫ w : R3, (heatSmoothLap s f w) ^ 2 =
      ∫ z₁ : R3, ∫ z₂ : R3, f z₁ * f z₂ * heatKernelBiLap (2 * s) (z₁ - z₂) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hk_lap_int : Integrable (heatKernelLap s) := by
    refine Integrable.mono' ((integrable_heatKernel (by linarith : 0 < 2 * s)).const_mul (12 / s))
      (continuous_heatKernelLap_right s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_heatKernelLap_le hs y)
  have h3_int : Integrable (fun q : R3 × (R3 × R3) =>
      (heatKernelLap s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2))
      (volume.prod (volume.prod volume)) := by
    have hcont : Continuous (fun q : R3 × (R3 × R3) =>
        (heatKernelLap s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)) :=
      (((continuous_heatKernelLap_right s).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        (hf.comp (continuous_fst.comp continuous_snd))).mul
        (((continuous_heatKernelLap_right s).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).mul
          (hf.comp (continuous_snd.comp continuous_snd)))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ q : R3 × (R3 × R3),
        ‖(heatKernelLap s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)‖ₑ ≤
        ENNReal.ofReal ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
          (ENNReal.ofReal (heatKernel (2 * s) (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) := by
      intro q
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul]
      have h1 := abs_heatKernelLap_le hs (q.1 - q.2.1)
      have h2a := abs_heatKernelLap_le hs (q.1 - q.2.2)
      rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at h2a
      have hle1 : Real.exp (-‖q.1 - q.2.2‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : |heatKernelLap s (q.1 - q.2.2)| ≤ (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
        calc |heatKernelLap s (q.1 - q.2.2)|
            ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖q.1 - q.2.2‖ ^ 2 / (4 * (2 * s)))) := h2a
          _ ≤ (12 / s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
          _ = (12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
      have hprod_le : |heatKernelLap s (q.1 - q.2.1)| * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|) ≤
          ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
            (heatKernel (2 * s) (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|) := by
        have hmul12 : |heatKernelLap s (q.1 - q.2.1)| * |heatKernelLap s (q.1 - q.2.2)| ≤
            ((12 / s) * heatKernel (2 * s) (q.1 - q.2.1)) * ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
        calc |heatKernelLap s (q.1 - q.2.1)| * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|)
            = (|heatKernelLap s (q.1 - q.2.1)| * |heatKernelLap s (q.1 - q.2.2)|) * (|f q.2.1| * |f q.2.2|) := by ring
          _ ≤ (((12 / s) * heatKernel (2 * s) (q.1 - q.2.1)) *
                ((12 / s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)))) * (|f q.2.1| * |f q.2.2|) :=
              mul_le_mul_of_nonneg_right hmul12 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
                (heatKernel (2 * s) (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|) := by ring
      calc ENNReal.ofReal (|heatKernelLap s (q.1 - q.2.1)| * |f q.2.1| * (|heatKernelLap s (q.1 - q.2.2)| * |f q.2.2|))
          ≤ ENNReal.ofReal (((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (heatKernel (2 * s) (q.1 - q.2.1) * |f q.2.1| * |f q.2.2|)) := ENNReal.ofReal_le_ofReal hprod_le
        _ = ENNReal.ofReal ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (ENNReal.ofReal (heatKernel (2 * s) (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)),
              ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    have hm_dom : Measurable (fun q : R3 × (R3 × R3) =>
        ENNReal.ofReal (heatKernel (2 * s) (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|) :=
      ((ENNReal.measurable_ofReal.comp
        ((continuous_heatKernel_right (2 * s)).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable).mul
        (ENNReal.measurable_ofReal.comp (hf.abs.comp (continuous_fst.comp continuous_snd)).measurable)).mul
        (ENNReal.measurable_ofReal.comp (hf.abs.comp (continuous_snd.comp continuous_snd)).measurable)
    calc ∫⁻ q : R3 × (R3 × R3),
          ‖(heatKernelLap s (q.1 - q.2.1) * f q.2.1) * (heatKernelLap s (q.1 - q.2.2) * f q.2.2)‖ₑ
          ∂(volume.prod (volume.prod volume))
        ≤ ∫⁻ q : R3 × (R3 × R3),
            ENNReal.ofReal ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
              (ENNReal.ofReal (heatKernel (2 * s) (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|)
            ∂(volume.prod (volume.prod volume)) := lintegral_mono hpt
      _ = ENNReal.ofReal ((12 / s) ^ 2 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
            ∫⁻ q : R3 × (R3 × R3),
              ENNReal.ofReal (heatKernel (2 * s) (q.1 - q.2.1)) * ENNReal.ofReal |f q.2.1| * ENNReal.ofReal |f q.2.2|
            ∂(volume.prod (volume.prod volume)) := lintegral_const_mul _ hm_dom
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [lintegral_prod_symm _ hm_dom.aemeasurable]
          have hinner : ∀ p : R3 × R3,
              ∫⁻ w : R3, ENNReal.ofReal (heatKernel (2 * s) (w - p.1)) * ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| =
              ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| := fun p => by
            have hmul : ∀ w : R3,
                ENNReal.ofReal (heatKernel (2 * s) (w - p.1)) * ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2| =
                (ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2|) * ENNReal.ofReal (heatKernel (2 * s) (w - p.1)) :=
              fun _ => by ring
            simp_rw [hmul]
            have hmw : Measurable (fun w : R3 => ENNReal.ofReal (heatKernel (2 * s) (w - p.1))) :=
              ENNReal.measurable_ofReal.comp ((continuous_heatKernel_right (2 * s)).comp (continuous_id.sub continuous_const)).measurable
            rw [lintegral_const_mul _ hmw]
            have hint1 : ∫⁻ w : R3, ENNReal.ofReal (heatKernel (2 * s) (w - p.1)) = 1 := by
              rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel (by linarith : 0 < 2 * s)).comp_sub_right p.1)
                (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
                integral_sub_right_eq_self (heatKernel (2 * s)) p.1,
                integral_heatKernel (by linarith : 0 < 2 * s), ENNReal.ofReal_one]
            rw [hint1, mul_one]
          simp_rw [hinner]
          have hm_f : Measurable (fun z : R3 => ENNReal.ofReal |f z|) :=
            ENNReal.measurable_ofReal.comp hf.abs.measurable
          have hm2 : AEMeasurable (fun p : R3 × R3 => ENNReal.ofReal |f p.1| * ENNReal.ofReal |f p.2|)
              (volume.prod volume) := ((hm_f.comp measurable_fst).mul (hm_f.comp measurable_snd)).aemeasurable
          rw [lintegral_prod _ hm2]
          have hfi : ∫⁻ z : R3, ENNReal.ofReal |f z| < ⊤ := by
            have h2 := hf_int.2
            rw [HasFiniteIntegral] at h2
            simpa only [Real.eNorm_eq_ofReal_abs] using h2
          simp_rw [lintegral_const_mul _ hm_f]
          rw [lintegral_mul_const _ hm_f]
          exact ENNReal.mul_lt_top hfi hfi
  have hlhs : ∫ w : R3, (heatSmoothLap s f w) ^ 2 =
      ∫ w : R3, ∫ p : R3 × R3,
        (heatKernelLap s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) ∂(volume.prod volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [sq, integral_prod_mul (f := fun z => heatKernelLap s (w - z) * f z)
      (g := fun z => heatKernelLap s (w - z) * f z)]
    rfl
  have hinner : ∀ p : R3 × R3,
      ∫ w : R3, (heatKernelLap s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) =
      f p.1 * f p.2 * heatKernelBiLap (2 * s) (p.1 - p.2) := fun p => by
    have hrew : (fun w : R3 => (heatKernelLap s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2)) =
        fun w => (f p.1 * f p.2) * (heatKernelLap s (p.1 - w) * heatKernelLap s (w - p.2)) := by
      ext w
      have hsym : heatKernelLap s (w - p.1) = heatKernelLap s (p.1 - w) := by
        unfold heatKernelLap; rw [norm_sub_rev, heatKernel_sub_comm]
      rw [hsym]; ring
    rw [hrew, integral_const_mul, integral_heatKernelLap_mul_lap hs hs p.1 p.2, two_mul]
  have hswap : ∫ w : R3, ∫ p : R3 × R3,
      (heatKernelLap s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2) ∂(volume.prod volume) =
      ∫ p : R3 × R3, (∫ w : R3,
      (heatKernelLap s (w - p.1) * f p.1) * (heatKernelLap s (w - p.2) * f p.2)) ∂(volume.prod volume) := by
    rw [← integral_prod _ h3_int, integral_prod_symm _ h3_int]
  rw [hlhs, hswap]
  simp_rw [hinner]
  have hp_int : Integrable (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelBiLap (2 * s) (p.1 - p.2))
      (volume.prod volume) := by
    have h1 := h3_int.integral_prod_right
    simpa only [hinner] using h1
  exact integral_prod _ hp_int

/-- **Energy dissipation inequality**:
For every continuous compactly supported `f` and `ε > 0`, `T > 0`,
`∫_{t ∈ (0, T]} ∫_w (Δ (p_{t/2 + ε} * f)(w))² dw dt ≤ gradEnergy ε f`. -/
theorem integral_Ioc_heatSmoothLap_sq_le {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∫ t in Set.Ioc (0 : ℝ) T, ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2 ≤ gradEnergy ε f := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  -- Joint integrability of (t, (z₁, z₂)) ↦ f z₁ * f z₂ * Δ²p_{t + 2ε}(z₁ - z₂) on (0, T] × R3 × R3
  have hjoint : Integrable (fun q : ℝ × (R3 × R3) =>
      f q.2.1 * f q.2.2 * heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2))
      (μI.prod (volume.prod volume)) := by
    let C : ℝ := (150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ))
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    have hcont : ContinuousOn (fun q : ℝ × (R3 × R3) =>
        f q.2.1 * f q.2.2 * heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2))
        (Set.Ioi (-2 * ε) ×ˢ Set.univ) := by
      unfold heatKernelBiLap
      have hpos : ∀ q ∈ (Set.Ioi (-2 * ε) ×ˢ (Set.univ : Set (R3 × R3))), 0 < q.1 + 2 * ε := fun q hq => by
        have : -2 * ε < q.1 := hq.1; linarith
      have hc_t : Continuous (fun q : ℝ × (R3 × R3) => q.1 + 2 * ε) :=
        continuous_fst.add continuous_const
      have hc_n2 : Continuous (fun q : ℝ × (R3 × R3) => ‖q.2.1 - q.2.2‖ ^ 2) :=
        (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).norm).pow 2
      have hc_f12 : Continuous (fun q : ℝ × (R3 × R3) => f q.2.1 * f q.2.2) :=
        (hf.comp (continuous_fst.comp continuous_snd)).mul (hf.comp (continuous_snd.comp continuous_snd))
      have h4ne : (4 : ℝ) ≠ 0 := by norm_num
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hk_cont : ContinuousOn (fun q : ℝ × (R3 × R3) => heatKernel (q.1 + 2 * ε) (q.2.1 - q.2.2))
          (Set.Ioi (-2 * ε) ×ˢ Set.univ) := by
        have hloc : Set.EqOn (fun q : ℝ × (R3 × R3) => heatKernel (q.1 + 2 * ε) (q.2.1 - q.2.2))
            (fun q => (4 * Real.pi * (q.1 + 2 * ε)) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (q.1 + 2 * ε))))
            (Set.Ioi (-2 * ε) ×ˢ Set.univ) := fun q hq => heatKernel_of_pos (hpos q hq) _
        refine ContinuousOn.congr ?_ hloc
        refine ContinuousOn.mul ?_ ?_
        · exact ContinuousOn.rpow_const ((continuous_const (y := 4 * Real.pi)).mul hc_t).continuousOn
            fun q hq => Or.inl (mul_ne_zero (mul_ne_zero h4ne Real.pi_ne_zero) (hpos q hq).ne')
        · exact ContinuousOn.rexp (ContinuousOn.div hc_n2.neg.continuousOn
            ((continuous_const (y := (4 : ℝ))).mul hc_t).continuousOn fun q hq => mul_ne_zero h4ne (hpos q hq).ne')
      refine ContinuousOn.mul hc_f12.continuousOn (ContinuousOn.mul ?_ hk_cont)
      refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (ContinuousOn.pow (ContinuousOn.sub ?_ ?_) 2)
      · exact ContinuousOn.div hc_n2.neg.continuousOn
          ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 3)).continuousOn fun q hq => mul_ne_zero h2ne (pow_ne_zero 3 (hpos q hq).ne')
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 2)).continuousOn fun q hq => mul_ne_zero h2ne (pow_ne_zero 2 (hpos q hq).ne')
      · exact ContinuousOn.div hc_n2.continuousOn
          ((continuous_const (y := (4 : ℝ))).mul (hc_t.pow 2)).continuousOn fun q hq => mul_ne_zero h4ne (pow_ne_zero 2 (hpos q hq).ne')
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (2 : ℝ))).mul hc_t).continuousOn fun q hq => mul_ne_zero h2ne (hpos q hq).ne'
    have hmeas : AEStronglyMeasurable (fun q : ℝ × (R3 × R3) =>
        f q.2.1 * f q.2.2 * heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2))
        (μI.prod (volume.prod volume)) := by
      let S : Set (ℝ × (R3 × R3)) := Set.Ioi (-2 * ε) ×ˢ Set.univ
      have hopen : IsOpen S := isOpen_Ioi.prod isOpen_univ
      have h_ae_mem : ∀ᵐ q : ℝ × (R3 × R3) ∂(μI.prod (volume.prod volume)), q ∈ S := by
        have hae : ∀ᵐ q : ℝ × (R3 × R3) ∂(μI.prod (volume.prod volume)), q.1 ∈ Set.Ioc (0 : ℝ) T := by
          rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Filter.Eventually.of_forall fun _ => ht
        filter_upwards [hae] with q hq
        exact ⟨Set.mem_Ioi.mpr (by linarith [hq.1]), trivial⟩
      have hrestr : (μI.prod (volume.prod volume)).restrict S = μI.prod (volume.prod volume) :=
        Measure.restrict_eq_self_of_ae_mem h_ae_mem
      rw [← hrestr]
      exact hcont.aestronglyMeasurable hopen.measurableSet
    have hdom : Integrable (fun q : ℝ × (R3 × R3) => C * (|f q.2.1| * |f q.2.2|))
        (μI.prod (volume.prod volume)) := by
      have h1 : Integrable (fun _ : ℝ => C) μI := integrable_const C
      have h2 : Integrable (fun p : R3 × R3 => |f p.1| * |f p.2|) (volume.prod volume) :=
        hf_int.abs.mul_prod hf_int.abs
      exact h1.mul_prod h2
    refine Integrable.mono' hdom hmeas ?_
    have hae : ∀ᵐ q : ℝ × (R3 × R3) ∂(μI.prod (volume.prod volume)), q.1 ∈ Set.Ioc (0 : ℝ) T := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Filter.Eventually.of_forall fun _ => ht
    filter_upwards [hae] with q hq
    have hpos : 0 < q.1 + 2 * ε := by linarith [hq.1]
    have hge : 2 * ε ≤ q.1 + 2 * ε := by linarith [hq.1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hbi := abs_heatKernelBiLap_le hpos (q.2.1 - q.2.2)
    rw [heatKernel_of_pos (by linarith : 0 < 2 * (q.1 + 2 * ε))] at hbi
    have hle1 : Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (2 * (q.1 + 2 * ε)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have h1 : 150 / (q.1 + 2 * ε) ^ 2 ≤ 150 / (2 * ε) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) ((sq_le_sq₀ (by positivity) hpos.le).mpr hge)
    have h2 : (4 * Real.pi * (2 * (q.1 + 2 * ε))) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
    have hbi_C : |heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2)| ≤ C := by
      calc |heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2)|
          ≤ (150 / (q.1 + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (q.1 + 2 * ε))) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * (2 * (q.1 + 2 * ε))))) := hbi
        _ ≤ (150 / (2 * ε) ^ 2) * ((4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
        _ = C := by dsimp only [C]; ring
    calc |f q.2.1| * |f q.2.2| * |heatKernelBiLap (q.1 + 2 * ε) (q.2.1 - q.2.2)|
        ≤ |f q.2.1| * |f q.2.2| * C := mul_le_mul_of_nonneg_left hbi_C (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = C * (|f q.2.1| * |f q.2.2|) := mul_comm _ _
  -- Rewrite inner integral using integral_heatSmoothLap_sq_eq_double and swap integrals
  have hstep1 : ∫ t in Set.Ioc (0 : ℝ) T, ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2 =
      ∫ t : ℝ, ∫ p : R3 × R3,
        f p.1 * f p.2 * heatKernelBiLap (t + 2 * ε) (p.1 - p.2) ∂(volume.prod volume) ∂μI := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hs : 0 < t / 2 + ε := by linarith [ht.1]
    have h2s : 2 * (t / 2 + ε) = t + 2 * ε := by ring
    rw [integral_heatSmoothLap_sq_eq_double hf hcomp hs, h2s]
    have hp_int : Integrable (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelBiLap (t + 2 * ε) (p.1 - p.2))
        (volume.prod volume) := by
      have hpos : 0 < t + 2 * ε := by linarith [ht.1]
      refine Integrable.mono' ((hf_int.abs.mul_prod hf_int.abs).const_mul
          ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))))
        (by
          unfold heatKernelBiLap
          have hcont : Continuous (fun p : R3 × R3 =>
              f p.1 * f p.2 * (((-‖p.1 - p.2‖ ^ 2 / (2 * (t + 2 * ε) ^ 3) + 3 / (2 * (t + 2 * ε) ^ 2)) +
                (‖p.1 - p.2‖ ^ 2 / (4 * (t + 2 * ε) ^ 2) - 3 / (2 * (t + 2 * ε))) ^ 2) *
                heatKernel (t + 2 * ε) (p.1 - p.2))) := by
            have hk : Continuous (fun p : R3 × R3 => heatKernel (t + 2 * ε) (p.1 - p.2)) :=
              (continuous_heatKernel_right _).comp (continuous_fst.sub continuous_snd)
            have hn2 : Continuous (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) :=
              ((continuous_fst.sub continuous_snd).norm).pow 2
            exact ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul
              ((((hn2.neg.div_const _).add continuous_const).add
                (((hn2.div_const _).sub continuous_const).pow 2)).mul hk)
          exact hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hbi := abs_heatKernelBiLap_le hpos (p.1 - p.2)
          rw [heatKernel_of_pos (by linarith : 0 < 2 * (t + 2 * ε))] at hbi
          have hle1 : Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          have hb : |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)| ≤
              (150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) := by
            calc |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
                ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) *
                    Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε))))) := hbi
              _ ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
              _ = (150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
          calc |f p.1| * |f p.2| * |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
              ≤ |f p.1| * |f p.2| * ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))) *
                  (|f p.1| * |f p.2|) := mul_comm _ _)
    exact (integral_prod _ hp_int).symm
  rw [hstep1, integral_integral_swap hjoint]
  -- Evaluate the inner time integral by 1D FTC
  have hftc : ∀ p : R3 × R3,
      ∫ t : ℝ, f p.1 * f p.2 * heatKernelBiLap (t + 2 * ε) (p.1 - p.2) ∂μI =
      f p.1 * f p.2 * heatKernelLap (T + 2 * ε) (p.1 - p.2) -
      f p.1 * f p.2 * heatKernelLap (2 * ε) (p.1 - p.2) := fun p => by
    dsimp only [μI]
    rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => heatKernelLap (s + 2 * ε) (p.1 - p.2))
          (heatKernelBiLap (t + 2 * ε) (p.1 - p.2)) t := fun t ht => by
      rw [Set.uIcc_of_le hT.le] at ht
      have hpos : 0 < t + 2 * ε := by linarith [ht.1]
      exact (hasDerivAt_heatKernelLap_time hpos (p.1 - p.2)).comp_add_const t (2 * ε)
    have hcont_t : ContinuousOn (fun t : ℝ => heatKernelBiLap (t + 2 * ε) (p.1 - p.2)) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      unfold heatKernelBiLap
      have hpos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < t + 2 * ε := fun t ht => by linarith [ht.1]
      have h4ne : (4 : ℝ) ≠ 0 := by norm_num
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hc_t : Continuous (fun t : ℝ => t + 2 * ε) := continuous_id.add continuous_const
      have hk : ContinuousOn (fun t : ℝ => heatKernel (t + 2 * ε) (p.1 - p.2)) (Set.Icc 0 T) := by
        refine ContinuousOn.congr ?_ (fun t ht => heatKernel_of_pos (hpos t ht) _)
        refine ContinuousOn.mul ?_ ?_
        · exact ContinuousOn.rpow_const ((continuous_const (y := 4 * Real.pi)).mul hc_t).continuousOn
            fun t ht => Or.inl (mul_ne_zero (mul_ne_zero h4ne Real.pi_ne_zero) (hpos t ht).ne')
        · exact ContinuousOn.rexp (ContinuousOn.div continuousOn_const
            ((continuous_const (y := (4 : ℝ))).mul hc_t).continuousOn fun t ht => mul_ne_zero h4ne (hpos t ht).ne')
      refine ContinuousOn.mul ?_ hk
      refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (ContinuousOn.pow (ContinuousOn.sub ?_ ?_) 2)
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 3)).continuousOn fun t ht => mul_ne_zero h2ne (pow_ne_zero 3 (hpos t ht).ne')
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 2)).continuousOn fun t ht => mul_ne_zero h2ne (pow_ne_zero 2 (hpos t ht).ne')
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (4 : ℝ))).mul (hc_t.pow 2)).continuousOn fun t ht => mul_ne_zero h4ne (pow_ne_zero 2 (hpos t ht).ne')
      · exact ContinuousOn.div continuousOn_const
          ((continuous_const (y := (2 : ℝ))).mul hc_t).continuousOn fun t ht => mul_ne_zero h2ne (hpos t ht).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t.intervalIntegrable]
    simp only [zero_add]
    ring
  simp_rw [hftc]
  have hint_lap : ∀ r : ℝ, 0 < r →
      Integrable (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelLap r (p.1 - p.2)) (volume.prod volume) := by
    intro r hr
    refine Integrable.mono' ((hf_int.abs.mul_prod hf_int.abs).const_mul
        ((12 / r) * (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ))))
      (by
        have hcont : Continuous (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelLap r (p.1 - p.2)) :=
          ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul
            ((continuous_heatKernelLap_right r).comp (continuous_fst.sub continuous_snd))
        exact hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have ha := abs_heatKernelLap_le hr (p.1 - p.2)
        rw [heatKernel_of_pos (by linarith : 0 < 2 * r)] at ha
        have hle1 : Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * r))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        have hb : |heatKernelLap r (p.1 - p.2)| ≤ (12 / r) * (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) := by
          calc |heatKernelLap r (p.1 - p.2)|
              ≤ (12 / r) * ((4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * r)))) := ha
            _ ≤ (12 / r) * ((4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
            _ = (12 / r) * (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
        calc |f p.1| * |f p.2| * |heatKernelLap r (p.1 - p.2)|
            ≤ |f p.1| * |f p.2| * ((12 / r) * (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = ((12 / r) * (4 * Real.pi * (2 * r)) ^ (-(3 / 2 : ℝ))) * (|f p.1| * |f p.2|) := mul_comm _ _)
  have hint1 := hint_lap (T + 2 * ε) (by linarith)
  have hint2 := hint_lap (2 * ε) (by linarith)
  rw [integral_sub hint1 hint2, integral_prod _ hint1, integral_prod _ hint2]
  have hE1 := gradEnergy_eq_double hf hcomp hε
  have hE2 := gradEnergy_eq_double hf hcomp (show 0 < T / 2 + ε by linarith)
  have h2eq : 2 * (T / 2 + ε) = T + 2 * ε := by ring
  rw [h2eq] at hE2
  have hnn : 0 ≤ gradEnergy (T / 2 + ε) f := gradEnergy_nonneg _ _
  linarith

/-- Semigroup identity for `Δ(p_{t + ε} * f)` integrated against a finite measure `μ`:
`∫ x, Δ(p_{t+ε} * f)(x) dμ(x) = ∫ w, (p_{t/2} * μ)(w) * Δ(p_{t/2 + ε} * f)(w) dw`. -/
lemma integral_heatSmoothLap_measure_eq {μ : Measure R3} [IsFiniteMeasure μ]
    {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∫ x : R3, heatSmoothLap (t + ε) f x ∂μ =
      ∫ w : R3, heatConv (t / 2) μ w * heatSmoothLap (t / 2 + ε) f w := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf hcomp
  have ht2 : 0 < t / 2 := half_pos ht
  have hte : 0 < t / 2 + ε := by linarith
  -- Pointwise semigroup: heatSmoothLap (t + ε) f x = ∫ w, heatKernel (t/2) (x - w) * heatSmoothLap (t/2 + ε) f w
  have hpt : ∀ x : R3, heatSmoothLap (t + ε) f x =
      ∫ w : R3, heatKernel (t / 2) (x - w) * heatSmoothLap (t / 2 + ε) f w := fun x => by
    unfold heatSmoothLap
    have hsplit : t + ε = t / 2 + (t / 2 + ε) := by ring
    have hker : ∀ z : R3, heatKernelLap (t + ε) (x - z) * f z =
        ∫ w : R3, heatKernel (t / 2) (x - w) * (heatKernelLap (t / 2 + ε) (w - z) * f z) := fun z => by
      rw [hsplit, ← integral_heatKernel_mul_lap ht2 hte x z, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
    simp_rw [hker]
    have hjoint : Integrable (fun p : R3 × R3 =>
        heatKernel (t / 2) (x - p.2) * (heatKernelLap (t / 2 + ε) (p.2 - p.1) * f p.1))
        (volume.prod volume) := by
      have hcont : Continuous (fun p : R3 × R3 =>
          heatKernel (t / 2) (x - p.2) * (heatKernelLap (t / 2 + ε) (p.2 - p.1) * f p.1)) :=
        ((continuous_heatKernel_right (t / 2)).comp (continuous_const.sub continuous_snd)).mul
          (((continuous_heatKernelLap_right (t / 2 + ε)).comp (continuous_snd.sub continuous_fst)).mul
            (hf.comp continuous_fst))
      let C : ℝ := (12 / (t / 2 + ε)) * (4 * Real.pi * (2 * (t / 2 + ε))) ^ (-(3 / 2 : ℝ))
      have hdom : Integrable (fun p : R3 × R3 =>
          C * (|f p.1| * heatKernel (t / 2) (x - p.2))) (volume.prod volume) :=
        (hf_int.abs.mul_prod ((integrable_heatKernel ht2).comp_sub_left x)).const_mul C
      refine Integrable.mono' hdom hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      have h1 := abs_heatKernelLap_le hte (p.2 - p.1)
      rw [heatKernel_of_pos (by linarith : 0 < 2 * (t / 2 + ε))] at h1
      have hle1 : Real.exp (-‖p.2 - p.1‖ ^ 2 / (4 * (2 * (t / 2 + ε)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : |heatKernelLap (t / 2 + ε) (p.2 - p.1)| ≤ C := by
        dsimp only [C]
        calc |heatKernelLap (t / 2 + ε) (p.2 - p.1)|
            ≤ (12 / (t / 2 + ε)) * ((4 * Real.pi * (2 * (t / 2 + ε))) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-‖p.2 - p.1‖ ^ 2 / (4 * (2 * (t / 2 + ε))))) := h1
          _ ≤ (12 / (t / 2 + ε)) * ((4 * Real.pi * (2 * (t / 2 + ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
          _ = (12 / (t / 2 + ε)) * (4 * Real.pi * (2 * (t / 2 + ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
      have hnn : 0 ≤ heatKernel (t / 2) (x - p.2) * |f p.1| :=
        mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)
      calc heatKernel (t / 2) (x - p.2) * (|heatKernelLap (t / 2 + ε) (p.2 - p.1)| * |f p.1|)
          = |heatKernelLap (t / 2 + ε) (p.2 - p.1)| * (heatKernel (t / 2) (x - p.2) * |f p.1|) := by ring
        _ ≤ C * (heatKernel (t / 2) (x - p.2) * |f p.1|) := mul_le_mul_of_nonneg_right h2 hnn
        _ = C * (|f p.1| * heatKernel (t / 2) (x - p.2)) := by ring
    rw [integral_integral_swap hjoint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const_mul]
  simp_rw [hpt]
  -- Swap ∫_μ x and ∫_w
  have hjoint2 : Integrable (fun p : R3 × R3 =>
      heatKernel (t / 2) (p.1 - p.2) * heatSmoothLap (t / 2 + ε) f p.2) (μ.prod volume) := by
    have hcont : Continuous (fun p : R3 × R3 =>
        heatKernel (t / 2) (p.1 - p.2) * heatSmoothLap (t / 2 + ε) f p.2) :=
      ((continuous_heatKernel_right (t / 2)).comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_heatSmoothLap hf hcomp hte).comp continuous_snd)
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbd_lap : ∀ w : R3, |heatSmoothLap (t / 2 + ε) f w| ≤ (12 / (t / 2 + ε)) * M :=
      fun w => abs_heatSmoothLap_le hf hM hbd hte w
    have hpt_e : ∀ p : R3 × R3,
        ‖heatKernel (t / 2) (p.1 - p.2) * heatSmoothLap (t / 2 + ε) f p.2‖ₑ ≤
        ENNReal.ofReal ((12 / (t / 2 + ε)) * M) * ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2)) := fun p => by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      have h1 : heatKernel (t / 2) (p.1 - p.2) * |heatSmoothLap (t / 2 + ε) f p.2| ≤
          ((12 / (t / 2 + ε)) * M) * heatKernel (t / 2) (p.1 - p.2) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hbd_lap p.2) (heatKernel_nonneg _ _)
      calc ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2) * |heatSmoothLap (t / 2 + ε) f p.2|)
          ≤ ENNReal.ofReal (((12 / (t / 2 + ε)) * M) * heatKernel (t / 2) (p.1 - p.2)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ((12 / (t / 2 + ε)) * M) * ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2)) :=
            ENNReal.ofReal_mul (by positivity)
    have hm_k : Measurable (fun p : R3 × R3 => ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_heatKernel_right (t / 2)).comp (continuous_fst.sub continuous_snd)).measurable
    calc ∫⁻ p : R3 × R3, ‖heatKernel (t / 2) (p.1 - p.2) * heatSmoothLap (t / 2 + ε) f p.2‖ₑ ∂(μ.prod volume)
        ≤ ∫⁻ p : R3 × R3, ENNReal.ofReal ((12 / (t / 2 + ε)) * M) *
            ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2)) ∂(μ.prod volume) := lintegral_mono hpt_e
      _ = ENNReal.ofReal ((12 / (t / 2 + ε)) * M) *
            ∫⁻ p : R3 × R3, ENNReal.ofReal (heatKernel (t / 2) (p.1 - p.2)) ∂(μ.prod volume) :=
          lintegral_const_mul _ hm_k
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [lintegral_prod _ hm_k.aemeasurable]
          have hinner : ∀ x : R3, ∫⁻ w : R3, ENNReal.ofReal (heatKernel (t / 2) (x - w)) = 1 := fun x => by
            rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel ht2).comp_sub_left x)
              (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
              integral_sub_left_eq_self (heatKernel (t / 2)) (volume : Measure R3) x,
              integral_heatKernel ht2, ENNReal.ofReal_one]
          simp_rw [hinner]
          rw [lintegral_one]
          exact measure_lt_top μ Set.univ
  rw [integral_integral_swap hjoint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [integral_mul_const]
  rfl

/-- Elementary optimization of `α/2 * A + 1/(2α) * B ≥ √A * √B` over `α > 0`. -/
private lemma le_sqrt_mul_sqrt_of_forall_am_gm {c A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ α : ℝ, 0 < α → c ≤ (α / 2) * A + (2 * α)⁻¹ * B) :
    c ≤ Real.sqrt A * Real.sqrt B := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    let α : ℝ := (B + 1) / c
    have hα : 0 < α := div_pos (by linarith) hlt
    have h1 := h α hα
    have hval : (α / 2) * 0 + (2 * α)⁻¹ * B = (B / (B + 1)) * (c / 2) := by
      dsimp only [α]; field_simp [hlt.ne', (show B + 1 ≠ 0 by linarith)]; ring
    have hfrac : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  · by_cases hB0 : B = 0
    · subst hB0
      rw [Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      let α : ℝ := c / (A + 1)
      have hα : 0 < α := div_pos hlt (by linarith)
      have h1 := h α hα
      have hval : (α / 2) * A + (2 * α)⁻¹ * 0 = (A / (A + 1)) * (c / 2) := by
        dsimp only [α]; field_simp [(show A + 1 ≠ 0 by linarith)]; ring
      have hfrac : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let α : ℝ := Real.sqrt B / Real.sqrt A
      have hα : 0 < α := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      have h1 := h α hα
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hneB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      have hval : (α / 2) * A + (2 * α)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        dsimp only [α]
        field_simp [hneA, hneB]
        rw [hsqA, hsqB]
        ring
      linarith

private lemma integrable_heatConv_of_pos {s : ℝ} (hs : 0 < s) (ρ : Measure R3) [IsFiniteMeasure ρ] :
    Integrable (heatConv s ρ) volume := by
  have hmeas_hc : Measurable (heatConv s ρ) :=
    (measurable_heatConv ρ).comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas_hc.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt_e : ∀ w : R3, ‖heatConv s ρ w‖ₑ =
      ∫⁻ x : R3, ENNReal.ofReal (heatKernel s (x - w)) ∂ρ := fun w => by
    rw [Real.eNorm_eq_ofReal (heatConv_nonneg s ρ w), heatConv,
      ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_measure hs ρ w)
        (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _)]
  simp_rw [hpt_e]
  have hm_k : Measurable (fun p : R3 × R3 => ENNReal.ofReal (heatKernel s (p.2 - p.1))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel_right s).comp (continuous_snd.sub continuous_fst)).measurable
  rw [← lintegral_prod _ hm_k.aemeasurable, lintegral_prod_symm _ hm_k.aemeasurable]
  have hinner : ∀ x : R3, ∫⁻ w : R3, ENNReal.ofReal (heatKernel s (x - w)) = 1 := fun x => by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel hs).comp_sub_left x)
      (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
      integral_sub_left_eq_self (heatKernel s) (volume : Measure R3) x,
      integral_heatKernel hs, ENNReal.ofReal_one]
  simp_rw [hinner, lintegral_one]
  exact measure_lt_top ρ Set.univ

set_option maxHeartbeats 400000 in
/-- **Heat-smoothed duality bound**: for any `μ, ν` with finite Coulomb energy, any continuous
compactly supported `f`, and any `ε > 0`,
`|∫ (p_ε * f) dμ - ∫ (p_ε * f) dν| ≤ √(D(μ - ν) / (4π)) * √(gradEnergy ε f)`. -/
theorem abs_integral_sub_heatSmooth_le {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν)
    {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| ≤
      Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) * Real.sqrt (gradEnergy ε f) := by
  have := hμ.isFinite
  have := hν.isFinite
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf hcomp
  have hD_nn : 0 ≤ coulombDiscrepancy μ ν / (4 * Real.pi) :=
    div_nonneg (coulombDiscrepancy_nonneg hμ hν) (by positivity)
  refine le_sqrt_mul_sqrt_of_forall_am_gm hD_nn (gradEnergy_nonneg ε f) fun α hα => ?_
  -- Show for every δ > 0 that |LHS| ≤ (α/2) * D/(4π) + (2α)⁻¹ * gradEnergy ε f + δ
  have hforall_δ : ∀ δ : ℝ, 0 < δ →
      |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| ≤
        (α / 2) * (coulombDiscrepancy μ ν / (4 * Real.pi)) + (2 * α)⁻¹ * gradEnergy ε f + δ := by
    intro δ hδ
    let mass : ℝ := (μ Set.univ).toReal + (ν Set.univ).toReal + 1
    have hmass_pos : 0 < mass := by dsimp only [mass]; positivity
    let If : ℝ := ∫ z : R3, |f z|
    have hIf_nn : 0 ≤ If := integral_nonneg fun _ => abs_nonneg _
    -- Pick T > 0 large enough that mass * (4π(T+ε))^{-3/2} * If ≤ δ
    let K : ℝ := (mass * (If + 1) / δ) ^ (2 / 3 : ℝ)
    let T : ℝ := max 1 K
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htail_bd : ∀ x : R3, |heatSmooth (T + ε) f x| ≤ δ / mass := fun x => by
      have hTe : 0 < T + ε := by linarith
      unfold heatSmooth
      have hcont : Continuous (fun z : R3 => heatKernel (T + ε) (x - z) * f z) :=
        ((continuous_heatKernel_right (T + ε)).comp (continuous_const.sub continuous_id)).mul hf
      have hpt : ∀ z : R3, ‖heatKernel (T + ε) (x - z) * f z‖ ≤
          (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * |f z| := fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hTe]
        have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * (T + ε))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        calc (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x - z‖ ^ 2 / (4 * (T + ε))) * |f z|
            ≤ (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
          _ = (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one]
      have hint : Integrable (fun z : R3 => heatKernel (T + ε) (x - z) * f z) :=
        Integrable.mono' (hf_int.abs.const_mul _) hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
      have h1 : |∫ z : R3, heatKernel (T + ε) (x - z) * f z| ≤
          (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * If := by
        calc |∫ z : R3, heatKernel (T + ε) (x - z) * f z|
            ≤ ∫ z : R3, ‖heatKernel (T + ε) (x - z) * f z‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z : R3, (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * |f z| :=
              integral_mono hint.norm (hf_int.abs.const_mul _) hpt
          _ = (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * If := integral_const_mul _ _
      have hK_le : K ≤ 4 * Real.pi * (T + ε) := by
        have hTK : K ≤ T := le_max_right _ _
        have hpi1 : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [show 0 ≤ K by dsimp only [K]; positivity]
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hpow_le : (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) ≤ δ / (mass * (If + 1)) := by
        have hinv : (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) ≤ K ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hK_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hK_pos _)
            (Real.rpow_le_rpow hK_pos.le hK_le (by norm_num))
        have hKval : K ^ (-(3 / 2 : ℝ)) = δ / (mass * (If + 1)) := by
          dsimp only [K]
          rw [← Real.rpow_mul (by positivity)]
          have hexp : (2 / 3 : ℝ) * -(3 / 2 : ℝ) = -1 := by norm_num
          rw [hexp, Real.rpow_neg_one, inv_div]
        linarith
      calc |∫ z : R3, heatKernel (T + ε) (x - z) * f z|
          ≤ (4 * Real.pi * (T + ε)) ^ (-(3 / 2 : ℝ)) * If := h1
        _ ≤ (δ / (mass * (If + 1))) * If := mul_le_mul_of_nonneg_right hpow_le hIf_nn
        _ ≤ (δ / (mass * (If + 1))) * (If + 1) := by gcongr; linarith
        _ = δ / mass := by field_simp [(show If + 1 ≠ 0 by linarith), hmass_pos.ne']
    -- Bound |∫ heatSmooth (T + ε) f dμ - ∫ heatSmooth (T + ε) f dν| ≤ δ
    have htail_diff : |∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν| ≤ δ := by
      have hTe : 0 < T + ε := by linarith
      have hint_μ : Integrable (heatSmooth (T + ε) f) μ :=
        Integrable.mono' (integrable_const (δ / mass)) (continuous_heatSmooth hf hcomp hTe).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact htail_bd x)
      have hint_ν : Integrable (heatSmooth (T + ε) f) ν :=
        Integrable.mono' (integrable_const (δ / mass)) (continuous_heatSmooth hf hcomp hTe).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact htail_bd x)
      have h1 : |∫ x : R3, heatSmooth (T + ε) f x ∂μ| ≤ (μ Set.univ).toReal * (δ / mass) := by
        calc |∫ x : R3, heatSmooth (T + ε) f x ∂μ|
            ≤ ∫ x : R3, ‖heatSmooth (T + ε) f x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _x : R3, (δ / mass) ∂μ :=
              integral_mono hint_μ.norm (integrable_const _) fun x => by rw [Real.norm_eq_abs]; exact htail_bd x
          _ = (μ Set.univ).toReal * (δ / mass) := by rw [integral_const, Measure.real_def, smul_eq_mul]
      have h2 : |∫ x : R3, heatSmooth (T + ε) f x ∂ν| ≤ (ν Set.univ).toReal * (δ / mass) := by
        calc |∫ x : R3, heatSmooth (T + ε) f x ∂ν|
            ≤ ∫ x : R3, ‖heatSmooth (T + ε) f x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _x : R3, (δ / mass) ∂ν :=
              integral_mono hint_ν.norm (integrable_const _) fun x => by rw [Real.norm_eq_abs]; exact htail_bd x
          _ = (ν Set.univ).toReal * (δ / mass) := by rw [integral_const, Measure.real_def, smul_eq_mul]
      calc |∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν|
          ≤ |∫ x : R3, heatSmooth (T + ε) f x ∂μ| + |∫ x : R3, heatSmooth (T + ε) f x ∂ν| := abs_sub _ _
        _ ≤ (μ Set.univ).toReal * (δ / mass) + (ν Set.univ).toReal * (δ / mass) := add_le_add h1 h2
        _ ≤ mass * (δ / mass) := by
            have hle : (μ Set.univ).toReal + (ν Set.univ).toReal ≤ mass := by dsimp only [mass]; linarith
            nlinarith [show 0 ≤ δ / mass by positivity]
        _ = δ := mul_div_cancel₀ δ hmass_pos.ne'
    -- FTC on [0, T] for every x : R3
    have hftc_x : ∀ x : R3, heatSmooth ε f x - heatSmooth (T + ε) f x =
        -(∫ t in Set.Ioc (0 : ℝ) T, heatSmoothLap (t + ε) f x) := fun x => by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun s : ℝ => heatSmooth (s + ε) f x) (heatSmoothLap (t + ε) f x) t := fun t ht => by
        rw [Set.uIcc_of_le hT.le] at ht
        exact (hasDerivAt_heatSmooth_time hf hcomp (by linarith [ht.1]) x).comp_add_const t ε
      have hcont_t : ContinuousOn (fun t : ℝ => heatSmoothLap (t + ε) f x) (Set.Icc 0 T) := by
        refine continuousOn_of_dominated (bound := fun z => (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) * |f z|) ?_ ?_ ?_ ?_
        · intro t _
          exact (((continuous_heatKernelLap_right (t + ε)).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
        · intro t ht
          refine Filter.Eventually.of_forall fun z => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hpos : 0 < t + ε := by linarith [ht.1]
          have hge : ε ≤ t + ε := by linarith [ht.1]
          have h1 := abs_heatKernelLap_le hpos (x - z)
          rw [heatKernel_of_pos (by linarith : 0 < 2 * (t + ε))] at h1
          have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * (t + ε)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          have ha : 12 / (t + ε) ≤ 12 / ε := div_le_div_of_nonneg_left (by norm_num) hε hge
          have hb : (4 * Real.pi * (2 * (t + ε))) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
          have hker : |heatKernelLap (t + ε) (x - z)| ≤ (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) := by
            calc |heatKernelLap (t + ε) (x - z)|
                ≤ (12 / (t + ε)) * ((4 * Real.pi * (2 * (t + ε))) ^ (-(3 / 2 : ℝ)) *
                    Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * (t + ε))))) := h1
              _ ≤ (12 / (t + ε)) * ((4 * Real.pi * (2 * (t + ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
              _ = (12 / (t + ε)) * (4 * Real.pi * (2 * (t + ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
              _ ≤ (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) :=
                  mul_le_mul ha hb (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
        · exact hf_int.abs.const_mul _
        · refine Filter.Eventually.of_forall fun z => ?_
          have hpos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < t + ε := fun t ht => by linarith [ht.1]
          have hc_t : Continuous (fun t : ℝ => t + ε) := continuous_id.add continuous_const
          have h4ne : (4 : ℝ) ≠ 0 := by norm_num
          have h2ne : (2 : ℝ) ≠ 0 := by norm_num
          have hk : ContinuousOn (fun t : ℝ => heatKernel (t + ε) (x - z)) (Set.Icc 0 T) := by
            refine ContinuousOn.congr ?_ (fun t ht => heatKernel_of_pos (hpos t ht) _)
            refine ContinuousOn.mul ?_ ?_
            · exact ContinuousOn.rpow_const ((continuous_const (y := 4 * Real.pi)).mul hc_t).continuousOn
                fun t ht => Or.inl (mul_ne_zero (mul_ne_zero h4ne Real.pi_ne_zero) (hpos t ht).ne')
            · exact ContinuousOn.rexp (ContinuousOn.div continuousOn_const
                ((continuous_const (y := (4 : ℝ))).mul hc_t).continuousOn fun t ht => mul_ne_zero h4ne (hpos t ht).ne')
          have hlap : ContinuousOn (fun t : ℝ => heatKernelLap (t + ε) (x - z)) (Set.Icc 0 T) := by
            unfold heatKernelLap
            refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_) hk
            · exact ContinuousOn.div continuousOn_const
                ((continuous_const (y := (4 : ℝ))).mul (hc_t.pow 2)).continuousOn
                fun t ht => mul_ne_zero h4ne (pow_ne_zero 2 (hpos t ht).ne')
            · exact ContinuousOn.div continuousOn_const
                ((continuous_const (y := (2 : ℝ))).mul hc_t).continuousOn
                fun t ht => mul_ne_zero h2ne (hpos t ht).ne'
          exact hlap.mul continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_t.intervalIntegrable_of_Icc hT.le)
      rw [intervalIntegral.integral_of_le hT.le, zero_add] at hftc
      linarith
    -- Integrate FTC against μ and ν and swap integrals
    let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    have hcont_tx : ContinuousOn (fun p : ℝ × R3 => heatSmoothLap (p.1 + ε) f p.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
      refine continuousOn_of_dominated
        (bound := fun z => (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) * |f z|) ?_ ?_ ?_ ?_
      · intro p _
        exact (((continuous_heatKernelLap_right (p.1 + ε)).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
      · intro p hp
        refine Filter.Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hpos : 0 < p.1 + ε := by linarith [hp.1.1]
        have hge : ε ≤ p.1 + ε := by linarith [hp.1.1]
        have h1 := abs_heatKernelLap_le hpos (p.2 - z)
        rw [heatKernel_of_pos (by linarith : 0 < 2 * (p.1 + ε))] at h1
        have hle1 : Real.exp (-‖p.2 - z‖ ^ 2 / (4 * (2 * (p.1 + ε)))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        have ha : 12 / (p.1 + ε) ≤ 12 / ε := div_le_div_of_nonneg_left (by norm_num) hε hge
        have hb : (4 * Real.pi * (2 * (p.1 + ε))) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
        have hker : |heatKernelLap (p.1 + ε) (p.2 - z)| ≤ (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) := by
          calc |heatKernelLap (p.1 + ε) (p.2 - z)|
              ≤ (12 / (p.1 + ε)) * ((4 * Real.pi * (2 * (p.1 + ε))) ^ (-(3 / 2 : ℝ)) *
                  Real.exp (-‖p.2 - z‖ ^ 2 / (4 * (2 * (p.1 + ε))))) := h1
            _ ≤ (12 / (p.1 + ε)) * ((4 * Real.pi * (2 * (p.1 + ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
            _ = (12 / (p.1 + ε)) * (4 * Real.pi * (2 * (p.1 + ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
            _ ≤ (12 / ε) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul ha hb (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hker (abs_nonneg _)
      · exact hf_int.abs.const_mul _
      · refine Filter.Eventually.of_forall fun z => ?_
        have hpos : ∀ p ∈ (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set R3)), 0 < p.1 + ε := fun p hp => by linarith [hp.1.1]
        have hc_t : Continuous (fun p : ℝ × R3 => p.1 + ε) := continuous_fst.add continuous_const
        have hc_n2 : Continuous (fun p : ℝ × R3 => ‖p.2 - z‖ ^ 2) :=
          ((continuous_snd.sub continuous_const).norm).pow 2
        have h4ne : (4 : ℝ) ≠ 0 := by norm_num
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hk : ContinuousOn (fun p : ℝ × R3 => heatKernel (p.1 + ε) (p.2 - z)) (Set.Icc 0 T ×ˢ Set.univ) := by
          refine ContinuousOn.congr ?_ (fun p hp => heatKernel_of_pos (hpos p hp) _)
          refine ContinuousOn.mul ?_ ?_
          · exact ContinuousOn.rpow_const ((continuous_const (y := 4 * Real.pi)).mul hc_t).continuousOn
              fun p hp => Or.inl (mul_ne_zero (mul_ne_zero h4ne Real.pi_ne_zero) (hpos p hp).ne')
          · exact ContinuousOn.rexp (ContinuousOn.div hc_n2.neg.continuousOn
              ((continuous_const (y := (4 : ℝ))).mul hc_t).continuousOn fun p hp => mul_ne_zero h4ne (hpos p hp).ne')
        have hlap : ContinuousOn (fun p : ℝ × R3 => heatKernelLap (p.1 + ε) (p.2 - z)) (Set.Icc 0 T ×ˢ Set.univ) := by
          unfold heatKernelLap
          refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_) hk
          · exact ContinuousOn.div hc_n2.continuousOn
              ((continuous_const (y := (4 : ℝ))).mul (hc_t.pow 2)).continuousOn
              fun p hp => mul_ne_zero h4ne (pow_ne_zero 2 (hpos p hp).ne')
          · exact ContinuousOn.div continuousOn_const
              ((continuous_const (y := (2 : ℝ))).mul hc_t).continuousOn
              fun p hp => mul_ne_zero h2ne (hpos p hp).ne'
        exact hlap.mul continuousOn_const
    have hjoint_lap_meas : ∀ (ρ : Measure R3) [IsFiniteMeasure ρ],
        Integrable (fun p : ℝ × R3 => heatSmoothLap (p.1 + ε) f p.2) (μI.prod ρ) := by
      intro ρ _
      let S : Set (ℝ × R3) := Set.Icc (0 : ℝ) T ×ˢ Set.univ
      have hae : ∀ᵐ p : ℝ × R3 ∂(μI.prod ρ), p.1 ∈ Set.Ioc (0 : ℝ) T := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Filter.Eventually.of_forall fun _ => ht
      have hmeas_ρ : AEStronglyMeasurable (fun p : ℝ × R3 => heatSmoothLap (p.1 + ε) f p.2) (μI.prod ρ) := by
        have haeS : ∀ᵐ p : ℝ × R3 ∂(μI.prod ρ), p ∈ S := by
          filter_upwards [hae] with p hp; exact ⟨Set.Ioc_subset_Icc_self hp, trivial⟩
        rw [← Measure.restrict_eq_self_of_ae_mem haeS]
        exact hcont_tx.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
      refine Integrable.mono' (integrable_const ((12 / ε) * M)) hmeas_ρ ?_
      filter_upwards [hae] with p hp
      rw [Real.norm_eq_abs]
      have hpos : 0 < p.1 + ε := by linarith [hp.1]
      calc |heatSmoothLap (p.1 + ε) f p.2|
          ≤ (12 / (p.1 + ε)) * M := abs_heatSmoothLap_le hf hM hbd hpos p.2
        _ ≤ (12 / ε) * M := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) hε (by linarith [hp.1])) hM
    have hftc_meas : ∀ (ρ : Measure R3) [IsFiniteMeasure ρ],
        ∫ x : R3, heatSmooth ε f x ∂ρ - ∫ x : R3, heatSmooth (T + ε) f x ∂ρ =
          -(∫ t in Set.Ioc (0 : ℝ) T, ∫ x : R3, heatSmoothLap (t + ε) f x ∂ρ) := by
      intro ρ _
      have hint1 : Integrable (heatSmooth ε f) ρ :=
        Integrable.mono' (integrable_const M) (continuous_heatSmooth hf hcomp hε).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_heatSmooth_le hf hM hbd hε x)
      have hint2 : Integrable (heatSmooth (T + ε) f) ρ :=
        Integrable.mono' (integrable_const M) (continuous_heatSmooth hf hcomp (by linarith)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_heatSmooth_le hf hM hbd (by linarith) x)
      rw [← integral_sub hint1 hint2]
      have hsub_eq : (fun x : R3 => heatSmooth ε f x - heatSmooth (T + ε) f x) =
          fun x => -(∫ t : ℝ, heatSmoothLap (t + ε) f x ∂μI) := funext hftc_x
      rw [hsub_eq, integral_neg, (integral_integral_swap (hjoint_lap_meas ρ)).symm]
    have hdiff_id : (∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν) -
        (∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν) =
        -(∫ t in Set.Ioc (0 : ℝ) T,
            ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w) := by
      have h1 := hftc_meas μ
      have h2 := hftc_meas ν
      have hsub_t : (∫ t in Set.Ioc (0 : ℝ) T, ∫ x : R3, heatSmoothLap (t + ε) f x ∂μ) -
          (∫ t in Set.Ioc (0 : ℝ) T, ∫ x : R3, heatSmoothLap (t + ε) f x ∂ν) =
          ∫ t in Set.Ioc (0 : ℝ) T,
            ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w := by
        have hint_t : ∀ (ρ : Measure R3) [IsFiniteMeasure ρ],
            IntegrableOn (fun t : ℝ => ∫ x : R3, heatSmoothLap (t + ε) f x ∂ρ) (Set.Ioc 0 T) volume :=
          fun ρ _ => (hjoint_lap_meas ρ).integral_prod_left
        rw [← integral_sub (hint_t μ) (hint_t ν)]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [integral_heatSmoothLap_measure_eq hf hcomp ht.1 hε,
          integral_heatSmoothLap_measure_eq hf hcomp ht.1 hε]
        have hint_w : ∀ (ρ : Measure R3) [IsFiniteMeasure ρ],
            Integrable (fun w : R3 => heatConv (t / 2) ρ w * heatSmoothLap (t / 2 + ε) f w) := by
          intro ρ _
          have hpos : 0 < t / 2 + ε := by linarith [ht.1]
          have hhc_int : Integrable (heatConv (t / 2) ρ) volume := by
            have hmeas_hc : Measurable (heatConv (t / 2) ρ) :=
              (measurable_heatConv ρ).comp (measurable_const.prodMk measurable_id)
            refine ⟨hmeas_hc.aestronglyMeasurable, ?_⟩
            rw [HasFiniteIntegral]
            have hpt_e : ∀ w : R3, ‖heatConv (t / 2) ρ w‖ₑ =
                ∫⁻ x : R3, ENNReal.ofReal (heatKernel (t / 2) (x - w)) ∂ρ := fun w => by
              rw [Real.eNorm_eq_ofReal (heatConv_nonneg (t / 2) ρ w), heatConv,
                ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_measure (half_pos ht.1) ρ w)
                  (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _)]
            simp_rw [hpt_e]
            have hm_k : Measurable (fun p : R3 × R3 => ENNReal.ofReal (heatKernel (t / 2) (p.2 - p.1))) :=
              ENNReal.measurable_ofReal.comp
                ((continuous_heatKernel_right (t / 2)).comp (continuous_snd.sub continuous_fst)).measurable
            rw [← lintegral_prod _ hm_k.aemeasurable, lintegral_prod_symm _ hm_k.aemeasurable]
            have hinner : ∀ x : R3, ∫⁻ w : R3, ENNReal.ofReal (heatKernel (t / 2) (x - w)) = 1 := fun x => by
              rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel (half_pos ht.1)).comp_sub_left x)
                (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
                integral_sub_left_eq_self (heatKernel (t / 2)) (volume : Measure R3) x,
                integral_heatKernel (half_pos ht.1), ENNReal.ofReal_one]
            simp_rw [hinner, lintegral_one]
            exact measure_lt_top ρ Set.univ
          refine Integrable.mono' (hhc_int.const_mul ((12 / (t / 2 + ε)) * M))
            (((measurable_heatConv ρ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
              (continuous_heatSmoothLap hf hcomp hpos).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatConv_nonneg _ _ _)]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_heatSmoothLap_le hf hM hbd hpos w) (heatConv_nonneg _ _ _)
        rw [← integral_sub (hint_w μ) (hint_w ν)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      linarith
    -- Pointwise AM-GM inside the double integral over (0, T] × R3
    have hmain_bd : |∫ t in Set.Ioc (0 : ℝ) T,
          ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w| ≤
        (α / 2) * (coulombDiscrepancy μ ν / (4 * Real.pi)) + (2 * α)⁻¹ * gradEnergy ε f := by
      -- Integrability of (heatConv μ - heatConv ν)² on (0, T] × R3
      have hsq_meas : Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
        have h1 := integrable_heatConv_sq hμ
        have h2 := integrable_heatConv_mul hμ hν
        have h3 := integrable_heatConv_sq hν
        have heq : (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2) =
            fun p => (heatConv (p.1 / 2) μ p.2) ^ 2 - 2 * (heatConv (p.1 / 2) μ p.2 * heatConv (p.1 / 2) ν p.2) +
              (heatConv (p.1 / 2) ν p.2) ^ 2 := funext fun _ => by ring
        rw [heq]
        exact (h1.sub (h2.const_mul 2)).add h3
      have hsq_Ioc : Integrable (fun p : ℝ × R3 => (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2)
          (μI.prod volume) := by
        have hle : μI.prod (volume : Measure R3) ≤ (volume.restrict (Set.Ioi (0 : ℝ))).prod volume :=
          Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) le_rfl
        exact hsq_meas.mono_measure hle
      -- Integrability of (heatSmoothLap (t/2 + ε) f w)² on (0, T] × R3
      have hlap_Ioc_int : IntegrableOn (fun t : ℝ => ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2)
          (Set.Ioc 0 T) volume := by
        have hcont_l : ContinuousOn (fun t : ℝ => ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2) (Set.Icc 0 T) := by
          -- Express via double integral and use dominated convergence on (z₁, z₂)
          have heq_on : Set.EqOn (fun t : ℝ => ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2)
              (fun t => ∫ p : R3 × R3, f p.1 * f p.2 * heatKernelBiLap (t + 2 * ε) (p.1 - p.2) ∂(volume.prod volume))
              (Set.Icc 0 T) := fun t ht => by
            dsimp only
            have hpos : 0 < t / 2 + ε := by linarith [ht.1]
            rw [integral_heatSmoothLap_sq_eq_double hf hcomp hpos]
            have h2t : 2 * (t / 2 + ε) = t + 2 * ε := by ring
            rw [h2t]
            have hp_int : Integrable (fun p : R3 × R3 => f p.1 * f p.2 * heatKernelBiLap (t + 2 * ε) (p.1 - p.2))
                (volume.prod volume) := by
              refine Integrable.mono' ((hf_int.abs.mul_prod hf_int.abs).const_mul
                  ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))))
                (by
                  have hk : Continuous (fun p : R3 × R3 => heatKernel (t + 2 * ε) (p.1 - p.2)) :=
                    (continuous_heatKernel_right _).comp (continuous_fst.sub continuous_snd)
                  have hn2 : Continuous (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) :=
                    ((continuous_fst.sub continuous_snd).norm).pow 2
                  have hbi : Continuous (fun p : R3 × R3 => heatKernelBiLap (t + 2 * ε) (p.1 - p.2)) := by
                    unfold heatKernelBiLap
                    exact (((hn2.neg.div_const _).add continuous_const).add
                      (((hn2.div_const _).sub continuous_const).pow 2)).mul hk
                  exact (((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul hbi).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun p => by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  have ht2ε : 0 < t + 2 * ε := by linarith
                  have hbi := abs_heatKernelBiLap_le ht2ε (p.1 - p.2)
                  rw [heatKernel_of_pos (by linarith : 0 < 2 * (t + 2 * ε))] at hbi
                  have hle1 : Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε)))) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
                  have hb : |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)| ≤
                      (150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) := by
                    calc |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
                        ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) *
                            Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε))))) := hbi
                      _ ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
                      _ = (150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
                  calc |f p.1| * |f p.2| * |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
                      ≤ |f p.1| * |f p.2| * ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))) :=
                        mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                    _ = ((150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ))) * (|f p.1| * |f p.2|) := mul_comm _ _)
            exact (integral_prod _ hp_int).symm
          refine ContinuousOn.congr ?_ heq_on
          refine continuousOn_of_dominated
            (bound := fun p : R3 × R3 => ((150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ))) * (|f p.1| * |f p.2|)) ?_ ?_ ?_ ?_
          · intro t _
            have hk : Continuous (fun p : R3 × R3 => heatKernel (t + 2 * ε) (p.1 - p.2)) :=
              (continuous_heatKernel_right _).comp (continuous_fst.sub continuous_snd)
            have hn2 : Continuous (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) :=
              ((continuous_fst.sub continuous_snd).norm).pow 2
            have hbi : Continuous (fun p : R3 × R3 => heatKernelBiLap (t + 2 * ε) (p.1 - p.2)) := by
              unfold heatKernelBiLap
              exact (((hn2.neg.div_const _).add continuous_const).add
                (((hn2.div_const _).sub continuous_const).pow 2)).mul hk
            exact (((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul hbi).aestronglyMeasurable
          · intro t ht
            refine Filter.Eventually.of_forall fun p => ?_
            have hpos : 0 < t + 2 * ε := by linarith [ht.1]
            have hge : 2 * ε ≤ t + 2 * ε := by linarith [ht.1]
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hbi := abs_heatKernelBiLap_le hpos (p.1 - p.2)
            rw [heatKernel_of_pos (by linarith : 0 < 2 * (t + 2 * ε))] at hbi
            have hle1 : Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε)))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have h1 : 150 / (t + 2 * ε) ^ 2 ≤ 150 / (2 * ε) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) ((sq_le_sq₀ (by positivity) hpos.le).mpr hge)
            have h2 : (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
            have hb : |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)| ≤
                (150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ)) := by
              calc |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
                  ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) *
                      Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * (2 * (t + 2 * ε))))) := hbi
                _ ≤ (150 / (t + 2 * ε) ^ 2) * ((4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
                _ = (150 / (t + 2 * ε) ^ 2) * (4 * Real.pi * (2 * (t + 2 * ε))) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
                _ ≤ (150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
            calc |f p.1| * |f p.2| * |heatKernelBiLap (t + 2 * ε) (p.1 - p.2)|
                ≤ |f p.1| * |f p.2| * ((150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              _ = ((150 / (2 * ε) ^ 2) * (4 * Real.pi * (4 * ε)) ^ (-(3 / 2 : ℝ))) * (|f p.1| * |f p.2|) := mul_comm _ _
          · exact (hf_int.abs.mul_prod hf_int.abs).const_mul _
          · refine Filter.Eventually.of_forall fun p => ?_
            have hpos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < t + 2 * ε := fun t ht => by linarith [ht.1]
            have h4ne : (4 : ℝ) ≠ 0 := by norm_num
            have h2ne : (2 : ℝ) ≠ 0 := by norm_num
            have hc_t : Continuous (fun t : ℝ => t + 2 * ε) := continuous_id.add continuous_const
            have hk : ContinuousOn (fun t : ℝ => heatKernel (t + 2 * ε) (p.1 - p.2)) (Set.Icc 0 T) := by
              refine ContinuousOn.congr ?_ (fun t ht => heatKernel_of_pos (hpos t ht) _)
              refine ContinuousOn.mul ?_ ?_
              · exact ContinuousOn.rpow_const ((continuous_const (y := 4 * Real.pi)).mul hc_t).continuousOn
                  fun t ht => Or.inl (mul_ne_zero (mul_ne_zero h4ne Real.pi_ne_zero) (hpos t ht).ne')
              · exact ContinuousOn.rexp (ContinuousOn.div continuousOn_const
                  ((continuous_const (y := (4 : ℝ))).mul hc_t).continuousOn fun t ht => mul_ne_zero h4ne (hpos t ht).ne')
            have hbi : ContinuousOn (fun t : ℝ => heatKernelBiLap (t + 2 * ε) (p.1 - p.2)) (Set.Icc 0 T) := by
              unfold heatKernelBiLap
              refine ContinuousOn.mul ?_ hk
              refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (ContinuousOn.pow (ContinuousOn.sub ?_ ?_) 2)
              · exact ContinuousOn.div continuousOn_const
                  ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 3)).continuousOn fun t ht => mul_ne_zero h2ne (pow_ne_zero 3 (hpos t ht).ne')
              · exact ContinuousOn.div continuousOn_const
                  ((continuous_const (y := (2 : ℝ))).mul (hc_t.pow 2)).continuousOn fun t ht => mul_ne_zero h2ne (pow_ne_zero 2 (hpos t ht).ne')
              · exact ContinuousOn.div continuousOn_const
                  ((continuous_const (y := (4 : ℝ))).mul (hc_t.pow 2)).continuousOn fun t ht => mul_ne_zero h4ne (pow_ne_zero 2 (hpos t ht).ne')
              · exact ContinuousOn.div continuousOn_const
                  ((continuous_const (y := (2 : ℝ))).mul hc_t).continuousOn fun t ht => mul_ne_zero h2ne (hpos t ht).ne'
            exact continuousOn_const.mul hbi
        exact (hcont_l.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      -- Per-t bound via pointwise AM-GM in w
      have hfor_t : ∀ᵐ t : ℝ ∂μI,
          ‖∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w‖ ≤
          (α / 2) * (∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) +
          (2 * α)⁻¹ * (∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2) := by
        have hae1 : ∀ᵐ t : ℝ ∂μI, Integrable (fun w : R3 => (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) volume :=
          hsq_Ioc.prod_right_ae
        have hae2 : ∀ᵐ t : ℝ ∂μI, t ∈ Set.Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
        filter_upwards [hae1, hae2] with t ht_sq ht_mem
        have hpos : 0 < t / 2 + ε := by linarith [ht_mem.1]
        have hlap_sq_int : Integrable (fun w : R3 => (heatSmoothLap (t / 2 + ε) f w) ^ 2) volume := by
          have hl1 : Integrable (heatSmoothLap (t / 2 + ε) f) volume := by
            have hs2 : 0 < 2 * (t / 2 + ε) := by linarith
            have hk_l : Integrable (heatKernel (2 * (t / 2 + ε))) volume := integrable_heatKernel hs2
            refine ⟨(continuous_heatSmoothLap hf hcomp hpos).aestronglyMeasurable, ?_⟩
            rw [HasFiniteIntegral]
            have hpt_l : ∀ w : R3, ‖heatSmoothLap (t / 2 + ε) f w‖ₑ ≤
                ENNReal.ofReal (12 / (t / 2 + ε)) *
                  ∫⁻ z : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) := fun w => by
              rw [Real.eNorm_eq_ofReal_abs]
              have hcont_z : Continuous (fun z : R3 => heatKernelLap (t / 2 + ε) (w - z) * f z) :=
                ((continuous_heatKernelLap_right _).comp (continuous_const.sub continuous_id)).mul hf
              have hdom_z : Integrable (fun z : R3 => ((12 / (t / 2 + ε)) * M) * heatKernel (2 * (t / 2 + ε)) (w - z)) volume :=
                (hk_l.comp_sub_left w).const_mul _
              have hint_z : Integrable (fun z : R3 => heatKernelLap (t / 2 + ε) (w - z) * f z) volume :=
                Integrable.mono' hdom_z hcont_z.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun z => by
                    rw [Real.norm_eq_abs, abs_mul]
                    calc |heatKernelLap (t / 2 + ε) (w - z)| * |f z|
                        ≤ ((12 / (t / 2 + ε)) * heatKernel (2 * (t / 2 + ε)) (w - z)) * M :=
                          mul_le_mul (abs_heatKernelLap_le hpos _) (hbd z) (abs_nonneg _)
                            (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
                      _ = ((12 / (t / 2 + ε)) * M) * heatKernel (2 * (t / 2 + ε)) (w - z) := by ring)
              have hcont_r : Continuous (fun z : R3 => heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) :=
                ((continuous_heatKernel_right _).comp (continuous_const.sub continuous_id)).mul hf.abs
              have hint_r : Integrable (fun z : R3 => heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) volume :=
                Integrable.mono' ((hk_l.comp_sub_left w).const_mul M) hcont_r.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun z => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_abs, mul_comm]
                    exact mul_le_mul_of_nonneg_right (hbd z) (heatKernel_nonneg _ _))
              have hle : |heatSmoothLap (t / 2 + ε) f w| ≤
                  (12 / (t / 2 + ε)) * ∫ z : R3, heatKernel (2 * (t / 2 + ε)) (w - z) * |f z| := by
                unfold heatSmoothLap
                rw [← integral_const_mul]
                calc |∫ z : R3, heatKernelLap (t / 2 + ε) (w - z) * f z|
                    ≤ ∫ z : R3, ‖heatKernelLap (t / 2 + ε) (w - z) * f z‖ := norm_integral_le_integral_norm _
                  _ ≤ ∫ z : R3, (12 / (t / 2 + ε)) * (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) := by
                      refine integral_mono hint_z.norm (hint_r.const_mul _) fun z => ?_
                      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
                      exact mul_le_mul_of_nonneg_right (abs_heatKernelLap_le hpos _) (abs_nonneg _)
              calc ENNReal.ofReal |heatSmoothLap (t / 2 + ε) f w|
                  ≤ ENNReal.ofReal ((12 / (t / 2 + ε)) * ∫ z : R3, heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) :=
                    ENNReal.ofReal_le_ofReal hle
                _ = ENNReal.ofReal (12 / (t / 2 + ε)) *
                      ENNReal.ofReal (∫ z : R3, heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) :=
                    ENNReal.ofReal_mul (by positivity)
                _ = ENNReal.ofReal (12 / (t / 2 + ε)) *
                      ∫⁻ z : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) := by
                    rw [ofReal_integral_eq_lintegral_ofReal hint_r
                      (Filter.Eventually.of_forall fun _ => mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _))]
            have hm_p : Measurable (fun p : R3 × R3 => ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (p.1 - p.2) * |f p.2|)) :=
              ENNReal.measurable_ofReal.comp
                (((continuous_heatKernel_right _).comp (continuous_fst.sub continuous_snd)).mul
                  (hf.abs.comp continuous_snd)).measurable
            have hm_w_int : Measurable (fun w : R3 => ∫⁻ z : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|)) :=
              hm_p.lintegral_prod_right'
            calc ∫⁻ w : R3, ‖heatSmoothLap (t / 2 + ε) f w‖ₑ
                ≤ ∫⁻ w : R3, ENNReal.ofReal (12 / (t / 2 + ε)) *
                    ∫⁻ z : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) :=
                  lintegral_mono hpt_l
              _ = ENNReal.ofReal (12 / (t / 2 + ε)) *
                    ∫⁻ w : R3, ∫⁻ z : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) :=
                  lintegral_const_mul _ hm_w_int
              _ = ENNReal.ofReal (12 / (t / 2 + ε)) *
                    ∫⁻ p : R3 × R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (p.1 - p.2) * |f p.2|) ∂(volume.prod volume) := by
                  rw [← lintegral_prod _ hm_p.aemeasurable]
              _ = ENNReal.ofReal (12 / (t / 2 + ε)) *
                    ∫⁻ z : R3, ∫⁻ w : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) := by
                  rw [lintegral_prod_symm _ hm_p.aemeasurable]
              _ < ⊤ := by
                  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
                  have hinner : ∀ z : R3, ∫⁻ w : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) =
                      ENNReal.ofReal |f z| := fun z => by
                    have hpt2 : ∀ w : R3, ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z) * |f z|) =
                        ENNReal.ofReal |f z| * ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z)) := fun w => by
                      rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
                    simp_rw [hpt2]
                    have hm_w : Measurable (fun w : R3 => ENNReal.ofReal (heatKernel (2 * (t / 2 + ε)) (w - z))) :=
                      ENNReal.measurable_ofReal.comp ((continuous_heatKernel_right _).comp (continuous_id.sub continuous_const)).measurable
                    rw [lintegral_const_mul _ hm_w,
                      ← ofReal_integral_eq_lintegral_ofReal (hk_l.comp_sub_right z) (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _),
                      integral_sub_right_eq_self (heatKernel (2 * (t / 2 + ε))) z,
                      integral_heatKernel hs2, ENNReal.ofReal_one, mul_one]
                  simp_rw [hinner]
                  have h2 := hf_int.2; rw [HasFiniteIntegral] at h2; simpa only [Real.eNorm_eq_ofReal_abs] using h2
          refine Integrable.mono' (hl1.abs.const_mul ((12 / (t / 2 + ε)) * M))
            ((continuous_heatSmoothLap hf hcomp hpos).pow 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
          exact mul_le_mul_of_nonneg_right (abs_heatSmoothLap_le hf hM hbd hpos w) (abs_nonneg _)
        have hamgm : ∀ w : R3,
            ‖(heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w‖ ≤
            (α / 2) * (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2 +
            (2 * α)⁻¹ * (heatSmoothLap (t / 2 + ε) f w) ^ 2 := fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          set a := |heatConv (t / 2) μ w - heatConv (t / 2) ν w|
          set b := |heatSmoothLap (t / 2 + ε) f w|
          have ha_sq : a ^ 2 = (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2 := sq_abs _
          have hb_sq : b ^ 2 = (heatSmoothLap (t / 2 + ε) f w) ^ 2 := sq_abs _
          rw [← ha_sq, ← hb_sq]
          have hsq_nn : 0 ≤ (α * a - b) ^ 2 / (2 * α) := div_nonneg (sq_nonneg _) (by positivity)
          have halg : (α / 2) * a ^ 2 + (2 * α)⁻¹ * b ^ 2 - a * b = (α * a - b) ^ 2 / (2 * α) := by
            field_simp [hα.ne']; ring
          linarith
        have hdom_w : Integrable (fun w : R3 =>
            (α / 2) * (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2 +
            (2 * α)⁻¹ * (heatSmoothLap (t / 2 + ε) f w) ^ 2) volume :=
          (ht_sq.const_mul (α / 2)).add (hlap_sq_int.const_mul (2 * α)⁻¹)
        have hprod_int : Integrable (fun w : R3 =>
            (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w) volume := by
          have hm : AEStronglyMeasurable (fun w : R3 =>
              (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w) volume :=
            ((((measurable_heatConv μ).comp (measurable_const.prodMk measurable_id)).sub
              ((measurable_heatConv ν).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mul
              (continuous_heatSmoothLap hf hcomp hpos).aestronglyMeasurable
          exact Integrable.mono' hdom_w hm (Filter.Eventually.of_forall hamgm)
        rw [Real.norm_eq_abs]
        calc |∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w|
            ≤ ∫ w : R3, ‖(heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ w : R3, ((α / 2) * (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2 +
                (2 * α)⁻¹ * (heatSmoothLap (t / 2 + ε) f w) ^ 2) :=
              integral_mono hprod_int.norm hdom_w hamgm
          _ = (α / 2) * (∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) +
                (2 * α)⁻¹ * (∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2) := by
              rw [integral_add (ht_sq.const_mul _) (hlap_sq_int.const_mul _),
                integral_const_mul, integral_const_mul]
      have hsq_outer_int : Integrable (fun t : ℝ => ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) μI :=
        hsq_Ioc.integral_prod_left
      have hrhs_int : Integrable (fun t : ℝ =>
          (α / 2) * (∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) +
          (2 * α)⁻¹ * (∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2)) μI :=
        (hsq_outer_int.const_mul (α / 2)).add (hlap_Ioc_int.const_mul (2 * α)⁻¹)
      have hlhs_int : Integrable (fun t : ℝ =>
          ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w) μI := by
        have h1 : Integrable (fun t : ℝ => ∫ x : R3, heatSmoothLap (t + ε) f x ∂μ) μI :=
          (hjoint_lap_meas μ).integral_prod_left
        have h2 : Integrable (fun t : ℝ => ∫ x : R3, heatSmoothLap (t + ε) f x ∂ν) μI :=
          (hjoint_lap_meas ν).integral_prod_left
        refine (h1.sub h2).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [Pi.sub_apply]
        rw [integral_heatSmoothLap_measure_eq hf hcomp ht.1 hε,
          integral_heatSmoothLap_measure_eq hf hcomp ht.1 hε]
        have hpos : 0 < t / 2 + ε := by linarith [ht.1]
        have hint_w : ∀ (ρ : Measure R3) [IsFiniteMeasure ρ],
            Integrable (fun w : R3 => heatConv (t / 2) ρ w * heatSmoothLap (t / 2 + ε) f w) := by
          intro ρ _
          have hhc_int : Integrable (heatConv (t / 2) ρ) volume :=
            integrable_heatConv_of_pos (half_pos ht.1) ρ
          refine Integrable.mono' (hhc_int.const_mul ((12 / (t / 2 + ε)) * M))
            (hhc_int.aestronglyMeasurable.mul
              (continuous_heatSmoothLap hf hcomp hpos).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatConv_nonneg _ _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_heatSmoothLap_le hf hM hbd hpos w) (heatConv_nonneg _ _ _)
        rw [← integral_sub (hint_w μ) (hint_w ν)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      have hsq_bd : ∫ t in Set.Ioc (0 : ℝ) T, ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2 ≤
          coulombDiscrepancy μ ν / (4 * Real.pi) := by
        rw [coulombDiscrepancy_eq_heatIntegral hμ hν]
        have hcancel : 4 * Real.pi * (∫ p : ℝ × R3, (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) / (4 * Real.pi) =
            ∫ p : ℝ × R3, (heatConv (p.1 / 2) μ p.2 - heatConv (p.1 / 2) ν p.2) ^ 2
            ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
          have h4pi : 4 * Real.pi ≠ 0 := by positivity
          field_simp [h4pi]
        rw [hcancel, ← integral_prod _ hsq_Ioc, integral_prod _ hsq_meas]
        rw [integral_prod _ hsq_Ioc]
        exact setIntegral_mono_set hsq_meas.integral_prod_left
          (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      have hlap_bd := integral_Ioc_heatSmoothLap_sq_le hf hcomp hε hT
      calc |∫ t in Set.Ioc (0 : ℝ) T,
            ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w|
          ≤ ∫ t in Set.Ioc (0 : ℝ) T,
              ‖∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) * heatSmoothLap (t / 2 + ε) f w‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) T,
              ((α / 2) * (∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) +
               (2 * α)⁻¹ * (∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2)) :=
            integral_mono_ae hlhs_int.norm hrhs_int hfor_t
        _ = (α / 2) * (∫ t in Set.Ioc (0 : ℝ) T, ∫ w : R3, (heatConv (t / 2) μ w - heatConv (t / 2) ν w) ^ 2) +
            (2 * α)⁻¹ * (∫ t in Set.Ioc (0 : ℝ) T, ∫ w : R3, (heatSmoothLap (t / 2 + ε) f w) ^ 2) := by
            rw [integral_add (hsq_outer_int.const_mul _) (hlap_Ioc_int.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (α / 2) * (coulombDiscrepancy μ ν / (4 * Real.pi)) + (2 * α)⁻¹ * gradEnergy ε f :=
            add_le_add (mul_le_mul_of_nonneg_left hsq_bd (by positivity))
              (mul_le_mul_of_nonneg_left hlap_bd (by positivity))
    -- Combine hmain_bd and htail_diff
    have htri : |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| ≤
        |(∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν) -
         (∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν)| +
        |∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν| := by
      have := abs_add_le
        ((∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν) -
         (∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν))
        (∫ x : R3, heatSmooth (T + ε) f x ∂μ - ∫ x : R3, heatSmooth (T + ε) f x ∂ν)
      simpa [sub_add_cancel] using this
    rw [hdiff_id, abs_neg] at htri
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (|∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| -
    ((α / 2) * (coulombDiscrepancy μ ν / (4 * Real.pi)) + (2 * α)⁻¹ * gradEnergy ε f)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hcontra := hforall_δ δ hδ
  dsimp only [δ] at hcontra
  linarith

private lemma heatSmooth_eq_shift (s : ℝ) (f : R3 → ℝ) (y : R3) :
    heatSmooth s f y = ∫ u : R3, heatKernel s u * f (y - u) := by
  have h1 : (∫ z : R3, heatKernel s (y - z) * f (y - (y - z))) =
      ∫ u : R3, heatKernel s u * f (y - u) :=
    integral_sub_left_eq_self (fun u : R3 => heatKernel s u * f (y - u)) volume y
  have h2 : (fun z : R3 => heatKernel s (y - z) * f (y - (y - z))) =
      fun z => heatKernel s (y - z) * f z := by
    ext z; congr 1; exact congrArg f (sub_sub_cancel y z)
  rw [h2] at h1
  exact h1

/-- Pointwise convergence of heat-kernel smoothing: `p_ε * f (x) → f(x)` as `ε → 0⁺`. -/
lemma tendsto_heatSmooth_pt {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f) (x : R3) :
    Filter.Tendsto (fun ε : ℝ => heatSmooth ε f x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf hcomp
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Continuity of f at x gives δ > 0 with ‖u‖ < δ → |f (x - u) - f x| < η / 2
  have hcont_at : ContinuousAt (fun u : R3 => f (x - u)) 0 :=
    (hf.comp (continuous_const.sub continuous_id)).continuousAt
  rw [Metric.continuousAt_iff] at hcont_at
  obtain ⟨δ, hδ, hδ_bd⟩ := hcont_at (η / 2) (half_pos hη)
  have hε₀_pos : 0 < η * δ ^ 2 / (96 * (M + 1)) := by positivity
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨η * δ ^ 2 / (96 * (M + 1)), hε₀_pos, fun ε ⟨hε_ball, hε_pos⟩ => ?_⟩
  rw [Set.mem_Ioi] at hε_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_ball
  change dist (heatSmooth ε f x) (f x) < η
  rw [Real.dist_eq]
  -- Rewrite heatSmooth ε f x - f x = ∫ u, heatKernel ε u * (f (x - u) - f x)
  have hsub_eq : heatSmooth ε f x - f x = ∫ u : R3, heatKernel ε u * (f (x - u) - f x) := by
    have hshift : heatSmooth ε f x = ∫ u : R3, heatKernel ε u * f (x - u) := heatSmooth_eq_shift ε f x
    have hconst : f x = ∫ u : R3, heatKernel ε u * f x := by
      rw [integral_mul_const, integral_heatKernel hε_pos, one_mul]
    have hint1 : Integrable (fun u : R3 => heatKernel ε u * f (x - u)) volume :=
      Integrable.mono' ((integrable_heatKernel hε_pos).const_mul M)
        ((continuous_heatKernel_right ε).mul (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hbd _) (heatKernel_nonneg _ _))
    have hint2 : Integrable (fun u : R3 => heatKernel ε u * f x) volume :=
      (integrable_heatKernel hε_pos).mul_const (f x)
    calc heatSmooth ε f x - f x
        = (∫ u : R3, heatKernel ε u * f (x - u)) - (∫ u : R3, heatKernel ε u * f x) := by
          rw [hshift]; exact congrArg ((∫ u : R3, heatKernel ε u * f (x - u)) - ·) hconst
      _ = ∫ u : R3, (heatKernel ε u * f (x - u) - heatKernel ε u * f x) :=
          (integral_sub hint1 hint2).symm
      _ = ∫ u : R3, heatKernel ε u * (f (x - u) - f x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  rw [hsub_eq]
  -- Pointwise bound: |p_ε(u) * (f(x-u) - f x)| ≤ (η/2) p_ε(u) + (48 (M + 1) ε / δ²) p_{2ε}(u)
  have hpt : ∀ u : R3, ‖heatKernel ε u * (f (x - u) - f x)‖ ≤
      (η / 2) * heatKernel ε u + (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u := fun u => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    by_cases hu : ‖u‖ < δ
    · have h1 : |f (x - u) - f x| < η / 2 := by
        have := hδ_bd (by simpa [dist_zero_right] using hu)
        simpa [Real.dist_eq, sub_zero] using this
      have h2 : heatKernel ε u * |f (x - u) - f x| ≤ (η / 2) * heatKernel ε u := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1.le (heatKernel_nonneg _ _)
      linarith [show 0 ≤ (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u by
        exact mul_nonneg (by positivity) (heatKernel_nonneg _ _)]
    · push Not at hu
      have hdiff : |f (x - u) - f x| ≤ 2 * (M + 1) := by
        calc |f (x - u) - f x| ≤ |f (x - u)| + |f x| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbd _) (hbd _)
          _ ≤ 2 * (M + 1) := by linarith
      -- Gaussian tail: p_ε(u) ≤ (24 ε / δ²) p_{2ε}(u) for ‖u‖ ≥ δ
      have htail : heatKernel ε u ≤ (24 * ε / δ ^ 2) * heatKernel (2 * ε) u := by
        rw [heatKernel_of_pos hε_pos, heatKernel_of_pos (by linarith : 0 < 2 * ε)]
        have hexp_split : Real.exp (-‖u‖ ^ 2 / (4 * ε)) =
            Real.exp (-‖u‖ ^ 2 / (8 * ε)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * ε))) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow : (4 * Real.pi * ε) ^ (-(3 / 2 : ℝ)) =
            2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) := by
          have h2' : 4 * Real.pi * (2 * ε) = 2 * (4 * Real.pi * ε) := by ring
          conv_rhs => rw [h2', Real.mul_rpow (by positivity) (by positivity)]
          rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
        have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
          have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
        have hδu : 1 ≤ ‖u‖ ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ)]
          exact (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hu
        have hmu := mul_exp_neg_le_one (show 0 ≤ ‖u‖ ^ 2 / (8 * ε) by positivity)
        have htail_exp : Real.exp (-‖u‖ ^ 2 / (8 * ε)) ≤ 8 * ε / δ ^ 2 := by
          calc Real.exp (-‖u‖ ^ 2 / (8 * ε))
              ≤ (‖u‖ ^ 2 / δ ^ 2) * Real.exp (-‖u‖ ^ 2 / (8 * ε)) := by
                have := mul_le_mul_of_nonneg_right hδu (Real.exp_pos (-‖u‖ ^ 2 / (8 * ε))).le
                linarith
            _ = (8 * ε / δ ^ 2) * ((‖u‖ ^ 2 / (8 * ε)) * Real.exp (-(‖u‖ ^ 2 / (8 * ε)))) := by
                rw [neg_div]; field_simp [hε_pos.ne', hδ.ne']
            _ ≤ (8 * ε / δ ^ 2) * 1 := mul_le_mul_of_nonneg_left hmu (by positivity)
            _ = 8 * ε / δ ^ 2 := mul_one _
        rw [hexp_split, hpow]
        calc 2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) *
              (Real.exp (-‖u‖ ^ 2 / (8 * ε)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * ε))))
            = (2 ^ (3 / 2 : ℝ) * Real.exp (-‖u‖ ^ 2 / (8 * ε))) *
              ((4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * ε)))) := by ring
          _ ≤ (3 * (8 * ε / δ ^ 2)) *
              ((4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * ε)))) := by
              gcongr
          _ = (24 * ε / δ ^ 2) *
              ((4 * Real.pi * (2 * ε)) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * ε)))) := by ring
      have hbd2 : heatKernel ε u * |f (x - u) - f x| ≤ (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u := by
        calc heatKernel ε u * |f (x - u) - f x|
            ≤ ((24 * ε / δ ^ 2) * heatKernel (2 * ε) u) * (2 * (M + 1)) :=
              mul_le_mul htail hdiff (abs_nonneg _) (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
          _ = (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u := by ring
      linarith [show 0 ≤ (η / 2) * heatKernel ε u by exact mul_nonneg (by positivity) (heatKernel_nonneg _ _)]
  have hdom_int : Integrable (fun u : R3 =>
      (η / 2) * heatKernel ε u + (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u) volume :=
    ((integrable_heatKernel hε_pos).const_mul _).add ((integrable_heatKernel (by linarith)).const_mul _)
  have hint_sub : Integrable (fun u : R3 => heatKernel ε u * (f (x - u) - f x)) volume :=
    Integrable.mono' hdom_int
      ((continuous_heatKernel_right ε).mul
        ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  have hbound_val : |∫ u : R3, heatKernel ε u * (f (x - u) - f x)| ≤ η / 2 + 48 * (M + 1) * ε / δ ^ 2 := by
    calc |∫ u : R3, heatKernel ε u * (f (x - u) - f x)|
        ≤ ∫ u : R3, ‖heatKernel ε u * (f (x - u) - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : R3, ((η / 2) * heatKernel ε u + (48 * (M + 1) * ε / δ ^ 2) * heatKernel (2 * ε) u) :=
          integral_mono hint_sub.norm hdom_int hpt
      _ = (η / 2) * (∫ u : R3, heatKernel ε u) + (48 * (M + 1) * ε / δ ^ 2) * (∫ u : R3, heatKernel (2 * ε) u) := by
          rw [integral_add ((integrable_heatKernel hε_pos).const_mul _) ((integrable_heatKernel (by linarith)).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = η / 2 + 48 * (M + 1) * ε / δ ^ 2 := by
          rw [integral_heatKernel hε_pos, integral_heatKernel (by linarith), mul_one, mul_one]
  have hsmall : 48 * (M + 1) * ε / δ ^ 2 < η / 2 := by
    have hmul := mul_lt_mul_of_pos_left hε_ball (show 0 < 48 * (M + 1) / δ ^ 2 by positivity)
    have hrhs : 48 * (M + 1) / δ ^ 2 * (η * δ ^ 2 / (96 * (M + 1))) = η / 2 := by
      field_simp [hδ.ne', (show M + 1 ≠ 0 by linarith)]; ring
    have hlhs : 48 * (M + 1) / δ ^ 2 * ε = 48 * (M + 1) * ε / δ ^ 2 := by ring
    linarith
  linarith

/-- Dominated convergence for `∫ (p_ε * f) dμ → ∫ f dμ` as `ε → 0⁺`. -/
lemma tendsto_integral_heatSmooth_zero {μ : Measure R3} [IsFiniteMeasure μ]
    {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f) :
    Filter.Tendsto (fun ε : ℝ => ∫ x : R3, heatSmooth ε f x ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x : R3, f x ∂μ)) := by
  obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf hcomp
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (continuous_heatSmooth hf hcomp hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact abs_heatSmooth_le hf hM hbd hε x
  · exact Filter.Eventually.of_forall fun x => tendsto_heatSmooth_pt hf hcomp x

/-- Elementary Jensen inequality for probability kernel `p_ε`:
`(∫ u, p_ε(u) g(u))² ≤ ∫ u, p_ε(u) g(u)²`. -/
private lemma sq_integral_heatKernel_mul_le {ε : ℝ} (hε : 0 < ε) {g : R3 → ℝ}
    (hg_int : Integrable (fun u : R3 => heatKernel ε u * g u) volume)
    (hg2_int : Integrable (fun u : R3 => heatKernel ε u * (g u) ^ 2) volume) :
    (∫ u : R3, heatKernel ε u * g u) ^ 2 ≤ ∫ u : R3, heatKernel ε u * (g u) ^ 2 := by
  set c : ℝ := ∫ u : R3, heatKernel ε u * g u
  have hnn : 0 ≤ ∫ u : R3, heatKernel ε u * (g u - c) ^ 2 :=
    integral_nonneg fun u => mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _)
  have hexp : (fun u : R3 => heatKernel ε u * (g u - c) ^ 2) =
      fun u => (heatKernel ε u * (g u) ^ 2 - (2 * c) * (heatKernel ε u * g u)) + c ^ 2 * heatKernel ε u :=
    funext fun u => by ring
  have h1 : Integrable (fun u : R3 => heatKernel ε u * (g u) ^ 2 - (2 * c) * (heatKernel ε u * g u)) volume :=
    hg2_int.sub (hg_int.const_mul (2 * c))
  have h2 : Integrable (fun u : R3 => c ^ 2 * heatKernel ε u) volume :=
    (integrable_heatKernel hε).const_mul (c ^ 2)
  rw [hexp, integral_add h1 h2, integral_sub hg2_int (hg_int.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, integral_heatKernel hε, mul_one] at hnn
  linarith

/-- For any `C¹` compactly supported `f` and `ε > 0`, `gradEnergy ε f ≤ ∫ ‖fderiv ℝ f x‖² dx`. -/
lemma gradEnergy_le_C1 {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    gradEnergy ε f ≤ ∫ x : R3, ‖fderiv ℝ f x‖ ^ 2 := by
  have hgrad_cont : Continuous (fun x : R3 => fderiv ℝ f x) := hf.continuous_fderiv (by simp)
  have hgrad_comp : HasCompactSupport (fun x : R3 => fderiv ℝ f x) := hcomp.fderiv ℝ
  obtain ⟨K_g, hK_g⟩ := hgrad_comp.exists_bound_of_continuous hgrad_cont
  have hKg_nn : 0 ≤ K_g := le_trans (norm_nonneg _) (hK_g 0)
  have hnorm_sq_int : Integrable (fun x : R3 => ‖fderiv ℝ f x‖ ^ 2) volume := by
    have hc : Continuous (fun x : R3 => ‖fderiv ℝ f x‖ ^ 2) := hgrad_cont.norm.pow 2
    have hcs : HasCompactSupport (fun x : R3 => ‖fderiv ℝ f x‖ ^ 2) :=
      hgrad_comp.comp_left (g := fun L : R3 →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
    exact hc.integrable_of_hasCompactSupport hcs
  -- Differentiate heatSmooth ε f (x + r • eVec k) = ∫ u, p_ε(u) f(x + r • eVec k - u) at r = 0
  have hgrad_eq : ∀ (x : R3) (k : Fin 3),
      heatSmoothGrad ε f x k = ∫ u : R3, heatKernel ε u * fderiv ℝ f (x - u) (eVec k) := by
    intro x k
    have hshift : ∀ r : ℝ, heatSmooth ε f (x + r • eVec k) =
        ∫ u : R3, heatKernel ε u * f (x + r • eVec k - u) := fun r =>
      heatSmooth_eq_shift ε f (x + r • eVec k)
    have hek_norm : ‖eVec k‖ = 1 := by simp [eVec]
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Metric.ball (0 : ℝ) 1)
      (F := fun r u => heatKernel ε u * f (x + r • eVec k - u))
      (F' := fun r u => heatKernel ε u * fderiv ℝ f (x + r • eVec k - u) (eVec k))
      (x₀ := 0) (bound := fun u => K_g * heatKernel ε u)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall fun r =>
        ((continuous_heatKernel_right ε).mul
          (hf.continuous.comp ((continuous_const (y := x + r • eVec k)).sub continuous_id))).aestronglyMeasurable)
      (by
        obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hf.continuous hcomp
        exact Integrable.mono' ((integrable_heatKernel hε).const_mul M)
          ((continuous_heatKernel_right ε).mul
            (hf.continuous.comp ((continuous_const (y := x + (0 : ℝ) • eVec k)).sub continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hbd _) (heatKernel_nonneg _ _)))
      ((continuous_heatKernel_right ε).mul
        ((hgrad_cont.comp ((continuous_const (y := x + (0 : ℝ) • eVec k)).sub continuous_id)).clm_apply
          continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
        have h1 : |fderiv ℝ f (x + r • eVec k - u) (eVec k)| ≤ K_g := by
          calc |fderiv ℝ f (x + r • eVec k - u) (eVec k)|
              = ‖fderiv ℝ f (x + r • eVec k - u) (eVec k)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (x + r • eVec k - u)‖ * ‖eVec k‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ K_g * 1 := mul_le_mul (hK_g _) hek_norm.le (norm_nonneg _) hKg_nn
            _ = K_g := mul_one _
        exact mul_le_mul_of_nonneg_right h1 (heatKernel_nonneg _ _))
      ((integrable_heatKernel hε).const_mul K_g)
      (Filter.Eventually.of_forall fun u r _ => by
        have hpath : HasDerivAt (fun t : ℝ => x + t • eVec k - u) (eVec k) r := by
          have h := (((hasDerivAt_id r).smul_const (eVec k)).const_add x).sub_const u
          rw [one_smul] at h
          exact h
        have hfd := ((hf.differentiable (by simp) (x + r • eVec k - u)).hasFDerivAt).comp_hasDerivAt r hpath
        exact hfd.const_mul (heatKernel ε u))
    have hd1 := hasDerivAt_heatSmooth_coord hf.continuous hcomp hε x k
    have hd2 : HasDerivAt (fun r : ℝ => heatSmooth ε f (x + r • eVec k))
        (∫ u : R3, heatKernel ε u * fderiv ℝ f (x - u) (eVec k)) 0 := by
      have hres := hdiff.2
      have hfn : (fun r : ℝ => ∫ u : R3, heatKernel ε u * f (x + r • eVec k - u)) =
          fun r => heatSmooth ε f (x + r • eVec k) := funext fun r => (hshift r).symm
      rw [hfn] at hres
      simpa only [zero_smul, add_zero] using hres
    exact hd1.unique hd2
  -- Pointwise Jensen + sum over k : Fin 3
  have hpt : ∀ x : R3, ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 ≤
      ∫ u : R3, heatKernel ε u * ‖fderiv ℝ f (x - u)‖ ^ 2 := fun x => by
    have hle_k : ∀ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 ≤
        ∫ u : R3, heatKernel ε u * (fderiv ℝ f (x - u) (eVec k)) ^ 2 := fun k => by
      rw [hgrad_eq x k]
      have hek_norm : ‖eVec k‖ = 1 := by simp [eVec]
      have h1_int : Integrable (fun u : R3 => heatKernel ε u * fderiv ℝ f (x - u) (eVec k)) volume :=
        Integrable.mono' ((integrable_heatKernel hε).const_mul K_g)
          ((continuous_heatKernel_right ε).mul
            ((hgrad_cont.comp (continuous_const.sub continuous_id)).clm_apply continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
            have hle : |fderiv ℝ f (x - u) (eVec k)| ≤ K_g := by
              calc |fderiv ℝ f (x - u) (eVec k)|
                  = ‖fderiv ℝ f (x - u) (eVec k)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ f (x - u)‖ * ‖eVec k‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ K_g * 1 := mul_le_mul (hK_g _) hek_norm.le (norm_nonneg _) hKg_nn
                _ = K_g := mul_one _
            exact mul_le_mul_of_nonneg_right hle (heatKernel_nonneg _ _))
      have h2_int : Integrable (fun u : R3 => heatKernel ε u * (fderiv ℝ f (x - u) (eVec k)) ^ 2) volume :=
        Integrable.mono' ((integrable_heatKernel hε).const_mul (K_g ^ 2))
          ((continuous_heatKernel_right ε).mul
            (((hgrad_cont.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).pow 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_of_nonneg (sq_nonneg _), mul_comm]
            have hle : |fderiv ℝ f (x - u) (eVec k)| ≤ K_g := by
              calc |fderiv ℝ f (x - u) (eVec k)|
                  = ‖fderiv ℝ f (x - u) (eVec k)‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ f (x - u)‖ * ‖eVec k‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ K_g * 1 := mul_le_mul (hK_g _) hek_norm.le (norm_nonneg _) hKg_nn
                _ = K_g := mul_one _
            have hsq : (fderiv ℝ f (x - u) (eVec k)) ^ 2 ≤ K_g ^ 2 := by
              rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hKg_nn).mpr hle
            exact mul_le_mul_of_nonneg_right hsq (heatKernel_nonneg _ _))
      exact sq_integral_heatKernel_mul_le hε h1_int h2_int
    have hsum_int : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun u : R3 => heatKernel ε u * (fderiv ℝ f (x - u) (eVec k)) ^ 2) volume := fun k _ => by
      have hek_norm : ‖eVec k‖ = 1 := by simp [eVec]
      exact Integrable.mono' ((integrable_heatKernel hε).const_mul (K_g ^ 2))
        ((continuous_heatKernel_right ε).mul
          (((hgrad_cont.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), abs_of_nonneg (sq_nonneg _), mul_comm]
          have hle : |fderiv ℝ f (x - u) (eVec k)| ≤ K_g := by
            calc |fderiv ℝ f (x - u) (eVec k)|
                = ‖fderiv ℝ f (x - u) (eVec k)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (x - u)‖ * ‖eVec k‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ K_g * 1 := mul_le_mul (hK_g _) hek_norm.le (norm_nonneg _) hKg_nn
              _ = K_g := mul_one _
          have hsq : (fderiv ℝ f (x - u) (eVec k)) ^ 2 ≤ K_g ^ 2 := by
            rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hKg_nn).mpr hle
          exact mul_le_mul_of_nonneg_right hsq (heatKernel_nonneg _ _))
    calc ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2
        ≤ ∑ k : Fin 3, ∫ u : R3, heatKernel ε u * (fderiv ℝ f (x - u) (eVec k)) ^ 2 :=
          Finset.sum_le_sum fun k _ => hle_k k
      _ = ∫ u : R3, ∑ k : Fin 3, heatKernel ε u * (fderiv ℝ f (x - u) (eVec k)) ^ 2 := by
          simp_rw [Fin.sum_univ_three]
          have h01 : Integrable (fun u : R3 =>
              heatKernel ε u * (fderiv ℝ f (x - u) (eVec 0)) ^ 2 +
              heatKernel ε u * (fderiv ℝ f (x - u) (eVec 1)) ^ 2) volume :=
            (hsum_int 0 (Finset.mem_univ _)).add (hsum_int 1 (Finset.mem_univ _))
          rw [← integral_add (hsum_int 0 (Finset.mem_univ _)) (hsum_int 1 (Finset.mem_univ _)),
            ← integral_add h01 (hsum_int 2 (Finset.mem_univ _))]
      _ = ∫ u : R3, heatKernel ε u * ‖fderiv ℝ f (x - u)‖ ^ 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [← Finset.mul_sum, fderiv_norm_sq_eq_sum_coords]
  -- Integrate over x and apply Fubini
  have hjoint : Integrable (fun p : R3 × R3 => heatKernel ε p.2 * ‖fderiv ℝ f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hcont : Continuous (fun p : R3 × R3 => heatKernel ε p.2 * ‖fderiv ℝ f (p.1 - p.2)‖ ^ 2) :=
      ((continuous_heatKernel_right ε).comp continuous_snd).mul
        ((hgrad_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2)
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt_e : ∀ p : R3 × R3, ‖heatKernel ε p.2 * ‖fderiv ℝ f (p.1 - p.2)‖ ^ 2‖ₑ =
        ENNReal.ofReal (heatKernel ε p.2) * ENNReal.ofReal (‖fderiv ℝ f (p.1 - p.2)‖ ^ 2) := fun p => by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _)),
        ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    simp_rw [hpt_e]
    have hm : Measurable (fun p : R3 × R3 =>
        ENNReal.ofReal (heatKernel ε p.2) * ENNReal.ofReal (‖fderiv ℝ f (p.1 - p.2)‖ ^ 2)) :=
      (ENNReal.measurable_ofReal.comp ((continuous_heatKernel_right ε).comp continuous_snd).measurable).mul
        (ENNReal.measurable_ofReal.comp ((hgrad_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable)
    rw [lintegral_prod_symm _ hm.aemeasurable]
    have hinner : ∀ u : R3, ∫⁻ x : R3, ENNReal.ofReal (heatKernel ε u) * ENNReal.ofReal (‖fderiv ℝ f (x - u)‖ ^ 2) =
        ENNReal.ofReal (heatKernel ε u) * ∫⁻ y : R3, ENNReal.ofReal (‖fderiv ℝ f y‖ ^ 2) := fun u => by
      have hm_x : Measurable (fun x : R3 => ENNReal.ofReal (‖fderiv ℝ f (x - u)‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hgrad_cont.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable
      rw [lintegral_const_mul _ hm_x]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal (hnorm_sq_int.comp_sub_right u) (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hnorm_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        integral_sub_right_eq_self (fun y : R3 => ‖fderiv ℝ f y‖ ^ 2) u]
    simp_rw [hinner]
    have hm_k : Measurable (fun y : R3 => ENNReal.ofReal (heatKernel ε y)) :=
      ENNReal.measurable_ofReal.comp (continuous_heatKernel_right ε).measurable
    rw [lintegral_mul_const _ hm_k]
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hε) (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _)]
      exact ENNReal.ofReal_lt_top
    · rw [← ofReal_integral_eq_lintegral_ofReal hnorm_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_lt_top
  have hlhs_int : Integrable (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) volume := by
    have hcont : Continuous (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) := by
      have h0 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 0) ^ 2) := (continuous_heatSmoothGrad hf.continuous hcomp hε 0).pow 2
      have h1 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 1) ^ 2) := (continuous_heatSmoothGrad hf.continuous hcomp hε 1).pow 2
      have h2 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 2) ^ 2) := (continuous_heatSmoothGrad hf.continuous hcomp hε 2).pow 2
      have hsum : (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) =
          fun x => (heatSmoothGrad ε f x 0) ^ 2 + (heatSmoothGrad ε f x 1) ^ 2 + (heatSmoothGrad ε f x 2) ^ 2 :=
        funext fun x => Fin.sum_univ_three _
      rw [hsum]; exact (h0.add h1).add h2
    refine Integrable.mono' hjoint.integral_prod_left hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hpt x
  unfold gradEnergy
  calc ∫ x : R3, ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2
      ≤ ∫ x : R3, ∫ u : R3, heatKernel ε u * ‖fderiv ℝ f (x - u)‖ ^ 2 :=
        integral_mono hlhs_int hjoint.integral_prod_left hpt
    _ = ∫ u : R3, ∫ x : R3, heatKernel ε u * ‖fderiv ℝ f (x - u)‖ ^ 2 := integral_integral_swap hjoint
    _ = ∫ u : R3, heatKernel ε u * ∫ y : R3, ‖fderiv ℝ f y‖ ^ 2 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [integral_const_mul, integral_sub_right_eq_self (fun y : R3 => ‖fderiv ℝ f y‖ ^ 2) u]
    _ = ∫ y : R3, ‖fderiv ℝ f y‖ ^ 2 := by
        rw [integral_mul_const, integral_heatKernel hε, one_mul]

/-- **Coulomb $\dot H^{-1}$ Duality (Direction 1, $C_c^1$ tests)**:
For any finite measures `μ, ν` with finite Coulomb energy and any `f ∈ C_c¹(ℝ³)`,
`|∫ f dμ - ∫ f dν| ≤ √(D(μ - ν) / (4π)) * √(∫ ‖fderiv ℝ f x‖² dx)`. -/
theorem abs_integral_sub_le_coulombDiscrepancy_C1 {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f) :
    |∫ x : R3, f x ∂μ - ∫ x : R3, f x ∂ν| ≤
      Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) *
        Real.sqrt (∫ x : R3, ‖fderiv ℝ f x‖ ^ 2) := by
  have := hμ.isFinite
  have := hν.isFinite
  have htend : Filter.Tendsto (fun ε : ℝ => |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |∫ x : R3, f x ∂μ - ∫ x : R3, f x ∂ν|) :=
    ((tendsto_integral_heatSmooth_zero hf.continuous hcomp).sub
      (tendsto_integral_heatSmooth_zero hf.continuous hcomp)).abs
  have hle_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| ≤
      Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) *
        Real.sqrt (∫ x : R3, ‖fderiv ℝ f x‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    calc |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν|
        ≤ Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) * Real.sqrt (gradEnergy ε f) :=
          abs_integral_sub_heatSmooth_le hμ hν hf.continuous hcomp hε
      _ ≤ Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) * Real.sqrt (∫ x : R3, ‖fderiv ℝ f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gradEnergy_le_C1 hf hcomp hε)) (Real.sqrt_nonneg _)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact le_of_tendsto htend hle_ev

/-- Directional derivative of `heatSmooth ε f` along any direction `v : R3`. -/
lemma hasDerivAt_heatSmooth_dir {f : R3 → ℝ} (hf : Continuous f) (hcomp : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (x v : R3) :
    HasDerivAt (fun r : ℝ => heatSmooth s f (x + r • v))
      (∑ k : Fin 3, v k * heatSmoothGrad s f x k) 0 := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport hcomp
  have hk_dir : ∀ (u : R3) (r : ℝ),
      HasDerivAt (fun t : ℝ => heatKernel s (u + t • v))
        (∑ k : Fin 3, v k * heatKernelGrad s (u + r • v) k) r := fun u r => by
    have hnorm : ∀ t : ℝ, ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := fun t => by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have heq : (fun t : ℝ => heatKernel s (u + t • v)) =
        fun t => (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2) / (4 * s)) := by
      ext t; rw [heatKernel_of_pos hs, hnorm]
    rw [heq]
    have harg : HasDerivAt (fun t : ℝ => -(‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2) / (4 * s))
        (-(2 * ⟪u, v⟫ + 2 * r * ‖v‖ ^ 2) / (4 * s)) r := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t * ⟪u, v⟫) (2 * ⟪u, v⟫) r := by
        simpa using ((hasDerivAt_id r).const_mul 2).mul_const ⟪u, v⟫
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 * ‖v‖ ^ 2) (2 * r * ‖v‖ ^ 2) r := by
        simpa using (hasDerivAt_pow 2 r).mul_const (‖v‖ ^ 2)
      have hsum := ((hasDerivAt_const r (‖u‖ ^ 2)).fun_add ha).fun_add hb
      convert (hsum.neg).div_const (4 * s) using 1
      ring
    have hd := (harg.exp).const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)))
    convert hd using 1
    have hinner : ∑ k : Fin 3, v k * (u + r • v) k = ⟪u, v⟫ + r * ‖v‖ ^ 2 := by
      have h1 : ⟪u + r • v, v⟫ = ∑ k : Fin 3, (u + r • v) k * v k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
      have h2 : ⟪u + r • v, v⟫ = ⟪u, v⟫ + r * ‖v‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [← h2, h1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hsum_eq : ∑ k : Fin 3, v k * heatKernelGrad s (u + r • v) k =
        -((⟪u, v⟫ + r * ‖v‖ ^ 2) / (2 * s)) * heatKernel s (u + r • v) := by
      unfold heatKernelGrad
      have hrew : ∀ k : Fin 3, v k * (-((u + r • v) k / (2 * s)) * heatKernel s (u + r • v)) =
          (v k * (u + r • v) k) * (-(1 / (2 * s)) * heatKernel s (u + r • v)) := fun k => by ring
      simp_rw [hrew, ← Finset.sum_mul, hinner]; ring
    rw [hsum_eq, heatKernel_of_pos hs, hnorm r]
    field_simp [hs.ne']
    ring
  let bound : R3 → ℝ := fun z =>
    (∑ k : Fin 3, |v k|) * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) * |f z|
  have hbound_int : Integrable bound volume := hf_int.abs.const_mul _
  have hF_meas : ∀ r : ℝ,
      AEStronglyMeasurable (fun z : R3 => heatKernel s ((x + r • v) - z) * f z) volume := fun r =>
    (((continuous_heatKernel_right s).comp
      ((continuous_const (y := x + r • v)).sub continuous_id)).mul hf).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun z : R3 =>
      (∑ k : Fin 3, v k * heatKernelGrad s ((x + (0 : ℝ) • v) - z) k) * f z) volume := by
    have hsum_c : Continuous (fun z : R3 => ∑ k : Fin 3, v k * heatKernelGrad s ((x + (0 : ℝ) • v) - z) k) := by
      have hrew : (fun z : R3 => ∑ k : Fin 3, v k * heatKernelGrad s ((x + (0 : ℝ) • v) - z) k) =
          fun z => v 0 * heatKernelGrad s ((x + (0 : ℝ) • v) - z) 0 +
                   v 1 * heatKernelGrad s ((x + (0 : ℝ) • v) - z) 1 +
                   v 2 * heatKernelGrad s ((x + (0 : ℝ) • v) - z) 2 := funext fun z => Fin.sum_univ_three _
      rw [hrew]
      exact ((continuous_const.mul ((continuous_heatKernelGrad_right s 0).comp (continuous_const.sub continuous_id))).add
        (continuous_const.mul ((continuous_heatKernelGrad_right s 1).comp (continuous_const.sub continuous_id)))).add
        (continuous_const.mul ((continuous_heatKernelGrad_right s 2).comp (continuous_const.sub continuous_id)))
    exact (hsum_c.mul hf).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball (0 : ℝ) 1)
    (F := fun r z => heatKernel s ((x + r • v) - z) * f z)
    (F' := fun r z => (∑ k : Fin 3, v k * heatKernelGrad s ((x + r • v) - z) k) * f z)
    (x₀ := 0) (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF_meas)
    (by
      refine Integrable.mono' (hf_int.abs.const_mul ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)))) (hF_meas 0)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), heatKernel_of_pos hs]
          have hle1 : Real.exp (-‖x + (0 : ℝ) • v - z‖ ^ 2 / (4 * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          calc (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x + (0 : ℝ) • v - z‖ ^ 2 / (4 * s)) * |f z|
              ≤ (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * 1 * |f z| := by gcongr
            _ = (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * |f z| := by rw [mul_one]))
    hF'_meas
    (Filter.Eventually.of_forall fun z r _ => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |∑ k : Fin 3, v k * heatKernelGrad s (x + r • v - z) k| ≤
          (∑ k : Fin 3, |v k|) * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) := by
        calc |∑ k : Fin 3, v k * heatKernelGrad s (x + r • v - z) k|
            ≤ ∑ k : Fin 3, |v k * heatKernelGrad s (x + r • v - z) k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin 3, |v k| * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              have hk := abs_heatKernelGrad_le hs (x + r • v - z) k
              rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at hk
              have hle1 : Real.exp (-‖x + r • v - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
              have h2 : |heatKernelGrad s (x + r • v - z) k| ≤
                  (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
                calc |heatKernelGrad s (x + r • v - z) k|
                    ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                        Real.exp (-‖x + r • v - z‖ ^ 2 / (4 * (2 * s)))) := hk
                  _ ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
                  _ = (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
              exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = (∑ k : Fin 3, |v k|) * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    hbound_int
    (Filter.Eventually.of_forall fun z r _ => by
      have hrew : (fun t : ℝ => heatKernel s ((x + t • v) - z) * f z) =
          fun t => heatKernel s ((x - z) + t • v) * f z := by
        ext t; exact congrArg (fun u => heatKernel s u * f z) (add_sub_right_comm x (t • v) z)
      rw [hrew]
      have hpt_eq : (x - z) + r • v = (x + r • v) - z := (add_sub_right_comm x (r • v) z).symm
      have hd := (hk_dir (x - z) r).mul_const (f z)
      rw [hpt_eq] at hd
      exact hd)
  have hres := hdiff.2
  have h0eq : (∫ z : R3, (∑ k : Fin 3, v k * heatKernelGrad s ((x + (0 : ℝ) • v) - z) k) * f z) =
      ∑ k : Fin 3, v k * heatSmoothGrad s f x k := by
    have hrew : ∀ z : R3, (∑ k : Fin 3, v k * heatKernelGrad s ((x + (0 : ℝ) • v) - z) k) * f z =
        ∑ k : Fin 3, v k * (heatKernelGrad s (x - z) k * f z) := fun z => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zero_smul, add_zero]; ring
    simp_rw [hrew]
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun z : R3 => v k * (heatKernelGrad s (x - z) k * f z)) volume := fun k _ => by
      refine Integrable.mono' (hf_int.abs.const_mul (|v k| * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)))))
        (continuous_const.mul (((continuous_heatKernelGrad_right s k).comp (continuous_const.sub continuous_id)).mul hf)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hk := abs_heatKernelGrad_le hs (x - z) k
          rw [heatKernel_of_pos (by linarith : 0 < 2 * s)] at hk
          have hle1 : Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          have h2 : |heatKernelGrad s (x - z) k| ≤
              (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
            calc |heatKernelGrad s (x - z) k|
                ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) *
                    Real.exp (-‖x - z‖ ^ 2 / (4 * (2 * s)))) := hk
              _ ≤ (4 / Real.sqrt s) * ((4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * 1) := by gcongr
              _ = (4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by rw [mul_one]
          calc |v k| * (|heatKernelGrad s (x - z) k| * |f z|)
              ≤ |v k| * (((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) * |f z|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (abs_nonneg _)
            _ = |v k| * ((4 / Real.sqrt s) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) * |f z| := by ring)
    simp_rw [Fin.sum_univ_three]
    have h01 : Integrable (fun z : R3 => v 0 * (heatKernelGrad s (x - z) 0 * f z) +
        v 1 * (heatKernelGrad s (x - z) 1 * f z)) volume :=
      (hint_k 0 (Finset.mem_univ _)).add (hint_k 1 (Finset.mem_univ _))
    rw [integral_add h01 (hint_k 2 (Finset.mem_univ _)),
      integral_add (hint_k 0 (Finset.mem_univ _)) (hint_k 1 (Finset.mem_univ _)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [h0eq] at hres
  exact hres

/-- Sharp Dirichlet energy bound for compactly supported Lipschitz functions:
if `f` is `K`-Lipschitz and vanishes outside `closedBall 0 S`, then
`gradEnergy ε f ≤ K² * ((4 / 3) * π * S³)`. -/
lemma gradEnergy_le_lipschitz {f : R3 → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K f)
    {S : ℝ} (hS : 0 < S) (hsupp : ∀ x : R3, S < ‖x‖ → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    gradEnergy ε f ≤ (K : ℝ) ^ 2 * ((4 / 3 : ℝ) * Real.pi * S ^ 3) := by
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) S) fun x hx => by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hx (hsupp x hnot)
  -- Pointwise bound: ∑_k (heatSmoothGrad ε f x k)² ≤ K² * (∫ u, p_ε(u) * 1_{B_S}(x - u))²
  have hpt_grad : ∀ x : R3,
      Real.sqrt (∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) ≤
        (K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
    intro x
    let g : R3 := ∑ k : Fin 3, heatSmoothGrad ε f x k • eVec k
    have hgk_all : ∀ k : Fin 3, g k = heatSmoothGrad ε f x k := fun k => by
      dsimp only [g]
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp [PiLp.add_apply, PiLp.smul_apply, eVec_apply]
    have hg_norm_sq : ‖g‖ ^ 2 = ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgk_all k, Real.norm_eq_abs, sq_abs]
    rw [← hg_norm_sq, Real.sqrt_sq (norm_nonneg g)]
    by_cases hg0 : g = 0
    · rw [hg0, norm_zero]
      exact mul_nonneg K.coe_nonneg (integral_nonneg fun u =>
        mul_nonneg (heatKernel_nonneg _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let v : R3 := ‖g‖⁻¹ • g
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
      have hdir_val : ∑ k : Fin 3, v k * heatSmoothGrad ε f x k = ‖g‖ := by
        have hvk : ∀ k : Fin 3, v k = ‖g‖⁻¹ * heatSmoothGrad ε f x k := fun k => by
          dsimp only [v]; rw [PiLp.smul_apply, smul_eq_mul, hgk_all k]
        simp_rw [hvk, mul_assoc, ← Finset.mul_sum, ← sq, ← hg_norm_sq]
        field_simp [hg_pos.ne']
      have hderiv := hasDerivAt_heatSmooth_dir hlip.continuous hcomp hε x v
      rw [hdir_val] at hderiv
      -- Difference quotient converges to ‖g‖ as r → 0⁺
      have htend_lhs : Filter.Tendsto (fun r : ℝ => |(heatSmooth ε f (x + r • v) - heatSmooth ε f x) / r|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖g‖) := by
        have hslope := hderiv.tendsto_slope_zero_right.abs
        rw [abs_of_pos hg_pos] at hslope
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r _
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
      -- Bound difference quotient for r > 0
      have hdiff_le : ∀ r : ℝ, 0 < r →
          |(heatSmooth ε f (x + r • v) - heatSmooth ε f x) / r| ≤
          (K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u) := by
        intro r hr
        have hshift : ∀ y : R3, heatSmooth ε f y = ∫ u : R3, heatKernel ε u * f (y - u) :=
          fun y => heatSmooth_eq_shift ε f y
        obtain ⟨_, _, M, hM, _, hbd⟩ := exists_bound_support_of_compact hlip.continuous hcomp
        have hint_y : ∀ y : R3, Integrable (fun u : R3 => heatKernel ε u * f (y - u)) volume := fun y =>
          Integrable.mono' ((integrable_heatKernel hε).const_mul M)
            ((continuous_heatKernel_right ε).mul (hlip.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hbd _) (heatKernel_nonneg _ _))
        rw [hshift (x + r • v), hshift x, ← integral_sub (hint_y _) (hint_y _), ← integral_div]
        have hrew : (fun u : R3 => (heatKernel ε u * f (x + r • v - u) - heatKernel ε u * f (x - u)) / r) =
            fun u => heatKernel ε u * ((f (x + r • v - u) - f (x - u)) / r) := funext fun u => by ring
        rw [hrew]
        have hpt_r : ∀ u : R3, ‖heatKernel ε u * ((f (x + r • v - u) - f (x - u)) / r)‖ ≤
            (K : ℝ) * (heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)) := fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          by_cases hu : x - u ∈ Metric.closedBall (0 : R3) (S + r)
          · rw [Set.indicator_of_mem hu, mul_one]
            have hlip_u : |f (x + r • v - u) - f (x - u)| ≤ (K : ℝ) * r := by
              have h1 := hlip.dist_le_mul (x + r • v - u) (x - u)
              rw [Real.dist_eq, dist_eq_norm] at h1
              have hsub_u : (x + r • v - u) - (x - u) = r • v := by abel
              rw [hsub_u, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv_norm, mul_one] at h1
              exact h1
            have hdiv_le : |(f (x + r • v - u) - f (x - u)) / r| ≤ (K : ℝ) := by
              rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hlip_u
            calc heatKernel ε u * |(f (x + r • v - u) - f (x - u)) / r|
                ≤ heatKernel ε u * (K : ℝ) := mul_le_mul_of_nonneg_left hdiv_le (heatKernel_nonneg _ _)
              _ = (K : ℝ) * heatKernel ε u := mul_comm _ _
          · rw [Set.indicator_of_notMem hu, mul_zero, mul_zero]
            rw [Metric.mem_closedBall, dist_zero_right] at hu
            push Not at hu
            have h1 : f (x - u) = 0 := hsupp (x - u) (by linarith)
            have h2 : f (x + r • v - u) = 0 := by
              apply hsupp
              have htri : ‖x - u‖ - ‖r • v‖ ≤ ‖x + r • v - u‖ := by
                have hdiff_v : x + r • v - u = (x - u) + r • v := by abel
                rw [hdiff_v]
                have := norm_sub_norm_le (x - u) (-(r • v))
                simpa [sub_neg_eq_add, norm_neg] using this
              have hrv : ‖r • v‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv_norm, mul_one]
              linarith
            rw [h1, h2, sub_self, zero_div, abs_zero, mul_zero]
        have hind_int : Integrable (fun u : R3 =>
            heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)) volume := by
          have hm : Measurable (fun u : R3 =>
              (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)) :=
            (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_const.sub measurable_id)
          refine Integrable.mono' (integrable_heatKernel hε)
            ((continuous_heatKernel_right ε).measurable.mul hm).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          have hle1 : |(Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)| ≤ 1 := by
            by_cases h : x - u ∈ Metric.closedBall (0 : R3) (S + r)
            · simp [Set.indicator_of_mem h]
            · simp [Set.indicator_of_notMem h]
          calc heatKernel ε u * |(Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)|
              ≤ heatKernel ε u * 1 := mul_le_mul_of_nonneg_left hle1 (heatKernel_nonneg _ _)
            _ = heatKernel ε u := mul_one _
        have hlhs_int : Integrable (fun u : R3 => heatKernel ε u * ((f (x + r • v - u) - f (x - u)) / r)) volume :=
          Integrable.mono' (hind_int.const_mul (K : ℝ))
            ((continuous_heatKernel_right ε).mul
              (((hlip.continuous.comp (continuous_const.sub continuous_id)).sub
                (hlip.continuous.comp (continuous_const.sub continuous_id))).div_const r)).aestronglyMeasurable
            (Filter.Eventually.of_forall hpt_r)
        calc |∫ u : R3, heatKernel ε u * ((f (x + r • v - u) - f (x - u)) / r)|
            ≤ ∫ u : R3, ‖heatKernel ε u * ((f (x + r • v - u) - f (x - u)) / r)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u : R3, (K : ℝ) * (heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u)) :=
              integral_mono hlhs_int.norm (hind_int.const_mul (K : ℝ)) hpt_r
          _ = (K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u) :=
              integral_const_mul _ _
      -- Limit of RHS as r → 0⁺ by dominated convergence
      have htend_rhs : Filter.Tendsto (fun r : ℝ =>
            (K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u))) := by
        refine Filter.Tendsto.const_mul (K : ℝ) ?_
        refine tendsto_integral_filter_of_dominated_convergence (heatKernel ε) ?_ ?_ (integrable_heatKernel hε) ?_
        · filter_upwards [self_mem_nhdsWithin] with r _
          exact ((continuous_heatKernel_right ε).measurable.mul
            ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
              (measurable_const.sub measurable_id))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with r _
          refine Filter.Eventually.of_forall fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
          by_cases h : x - u ∈ Metric.closedBall (0 : R3) (S + r)
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h, heatKernel_nonneg]
        · refine Filter.Eventually.of_forall fun u => ?_
          by_cases hu : ‖x - u‖ ≤ S
          · have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
                heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u) =
                heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
              filter_upwards [self_mem_nhdsWithin] with r hr
              have hmem1 : x - u ∈ Metric.closedBall (0 : R3) (S + r) := by
                rw [Metric.mem_closedBall, dist_zero_right]; linarith [Set.mem_Ioi.mp hr]
              have hmem2 : x - u ∈ Metric.closedBall (0 : R3) S := by
                rw [Metric.mem_closedBall, dist_zero_right]; exact hu
              rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
          · push Not at hu
            have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
                heatKernel ε u * (Metric.closedBall (0 : R3) (S + r)).indicator (fun _ => (1 : ℝ)) (x - u) =
                heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
              have hmem_nhds : Set.Ioo (0 : ℝ) (‖x - u‖ - S) ∈ nhdsWithin 0 (Set.Ioi 0) :=
                Ioo_mem_nhdsGT (by linarith)
              filter_upwards [hmem_nhds] with r hr
              have hnot1 : x - u ∉ Metric.closedBall (0 : R3) (S + r) := by
                rw [Metric.mem_closedBall, dist_zero_right]; linarith [hr.2]
              have hnot2 : x - u ∉ Metric.closedBall (0 : R3) S := by
                rw [Metric.mem_closedBall, dist_zero_right]; linarith
              rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hdiff_le r hr)
  -- Square pointwise bound + Jensen + Fubini
  have hpt_sq : ∀ x : R3, ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 ≤
      (K : ℝ) ^ 2 * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := fun x => by
    have h1 := hpt_grad x
    have hnn_sum : 0 ≤ ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2 ≤
        ((K : ℝ) * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) ^ 2 := by
      rw [← Real.sq_sqrt hnn_sum]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg K.coe_nonneg
        (integral_nonneg fun u => mul_nonneg (heatKernel_nonneg _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))).mpr h1
    have hind_int : Integrable (fun u : R3 =>
        heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) volume := by
      have hm : Measurable (fun u : R3 =>
          (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) :=
        (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_const.sub measurable_id)
      refine Integrable.mono' (integrable_heatKernel hε)
        ((continuous_heatKernel_right ε).measurable.mul hm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      by_cases h : x - u ∈ Metric.closedBall (0 : R3) S
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, heatKernel_nonneg]
    have hjensen : (∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) ^ 2 ≤
        ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
      have hsq_ind : (fun u : R3 => heatKernel ε u * ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) ^ 2) =
          fun u => heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
        ext u
        by_cases h : x - u ∈ Metric.closedBall (0 : R3) S
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
      have h := sq_integral_heatKernel_mul_le hε hind_int (by rwa [hsq_ind])
      rwa [hsq_ind] at h
    calc ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2
        ≤ (K : ℝ) ^ 2 * (∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) ^ 2 := by
          linarith [mul_pow (K : ℝ) (∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) 2]
      _ ≤ (K : ℝ) ^ 2 * ∫ u : R3, heatKernel ε u * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) :=
          mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
  -- Joint integrability of p_ε(u) * 1_{B_S}(x - u)
  have hvol_closed : volume (Metric.closedBall (0 : R3) S) = ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * S ^ 3) := by
    rw [EuclideanSpace.volume_closedBall (ι := Fin 3) (0 : R3) S]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hG, ← ENNReal.ofReal_pow hS.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt Real.pi_pos.le]
    rw [hpi3]
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq_ne]
  have hind_ball_int : Integrable ((Metric.closedBall (0 : R3) S).indicator (fun _ : R3 => (1 : ℝ))) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (by rw [hvol_closed]; exact ENNReal.ofReal_ne_top)
  have hjoint : Integrable (fun p : R3 × R3 =>
      heatKernel ε p.2 * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
      (volume.prod volume) := by
    have hm : Measurable (fun p : R3 × R3 =>
        heatKernel ε p.2 * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) :=
      ((continuous_heatKernel_right ε).comp continuous_snd).measurable.mul
        ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_fst.sub measurable_snd))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt_e : ∀ p : R3 × R3,
        ‖heatKernel ε p.2 * (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)‖ₑ =
        ENNReal.ofReal (heatKernel ε p.2) *
          ENNReal.ofReal ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) := fun p => by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (heatKernel_nonneg _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)),
        ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    simp_rw [hpt_e]
    have hm_e : Measurable (fun p : R3 × R3 => ENNReal.ofReal (heatKernel ε p.2) *
        ENNReal.ofReal ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (p.1 - p.2))) :=
      (ENNReal.measurable_ofReal.comp ((continuous_heatKernel_right ε).comp continuous_snd).measurable).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_fst.sub measurable_snd)))
    rw [lintegral_prod_symm _ hm_e.aemeasurable]
    have hinner : ∀ u : R3,
        ∫⁻ x : R3, ENNReal.ofReal (heatKernel ε u) *
          ENNReal.ofReal ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u)) =
        ENNReal.ofReal (heatKernel ε u) * ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * S ^ 3) := fun u => by
      have hm_x : Measurable (fun x : R3 =>
          ENNReal.ofReal ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_id.sub measurable_const))
      rw [lintegral_const_mul _ hm_x]
      congr 1
      rw [← ofReal_integral_eq_lintegral_ofReal (hind_ball_int.comp_sub_right u)
          (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        integral_sub_right_eq_self ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ))) u,
        integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
        Measure.real_def, hvol_closed, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
    simp_rw [hinner]
    have hm_k : Measurable (fun y : R3 => ENNReal.ofReal (heatKernel ε y)) :=
      ENNReal.measurable_ofReal.comp (continuous_heatKernel_right ε).measurable
    rw [lintegral_mul_const _ hm_k,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hε) (Filter.Eventually.of_forall fun _ => heatKernel_nonneg _ _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hlhs_int : Integrable (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) volume := by
    have hcont : Continuous (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) := by
      have h0 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 0) ^ 2) := (continuous_heatSmoothGrad hlip.continuous hcomp hε 0).pow 2
      have h1 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 1) ^ 2) := (continuous_heatSmoothGrad hlip.continuous hcomp hε 1).pow 2
      have h2 : Continuous (fun x : R3 => (heatSmoothGrad ε f x 2) ^ 2) := (continuous_heatSmoothGrad hlip.continuous hcomp hε 2).pow 2
      have hsum : (fun x : R3 => ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2) =
          fun x => (heatSmoothGrad ε f x 0) ^ 2 + (heatSmoothGrad ε f x 1) ^ 2 + (heatSmoothGrad ε f x 2) ^ 2 :=
        funext fun x => Fin.sum_univ_three _
      rw [hsum]; exact (h0.add h1).add h2
    refine Integrable.mono' (hjoint.integral_prod_left.const_mul ((K : ℝ) ^ 2)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hpt_sq x
  unfold gradEnergy
  calc ∫ x : R3, ∑ k : Fin 3, (heatSmoothGrad ε f x k) ^ 2
      ≤ ∫ x : R3, (K : ℝ) ^ 2 * ∫ u : R3, heatKernel ε u *
            (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) :=
        integral_mono hlhs_int (hjoint.integral_prod_left.const_mul _) hpt_sq
    _ = (K : ℝ) ^ 2 * ∫ x : R3, ∫ u : R3, heatKernel ε u *
            (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := integral_const_mul _ _
    _ = (K : ℝ) ^ 2 * ∫ u : R3, ∫ x : R3, heatKernel ε u *
            (Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ)) (x - u) := by
        rw [integral_integral_swap hjoint]
    _ = (K : ℝ) ^ 2 * ∫ u : R3, heatKernel ε u * ((4 / 3 : ℝ) * Real.pi * S ^ 3) := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [integral_const_mul,
          integral_sub_right_eq_self ((Metric.closedBall (0 : R3) S).indicator (fun _ => (1 : ℝ))) u,
          integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          Measure.real_def, hvol_closed, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
    _ = (K : ℝ) ^ 2 * ((4 / 3 : ℝ) * Real.pi * S ^ 3) := by
        rw [integral_mul_const, integral_heatKernel hε, one_mul]

/-- **Coulomb $\dot H^{-1}$ Duality (Direction 1, compactly supported Lipschitz tests)**:
For any finite measures `μ, ν` with finite Coulomb energy and any `K`-Lipschitz `f` vanishing
outside `closedBall 0 S` (`S > 0`),
`|∫ f dμ - ∫ f dν| ≤ √(D(μ - ν) / (4π)) * K * √((4/3) π S³) = K * √(D(μ - ν) * S³ / 3)`. -/
theorem abs_integral_sub_le_coulombDiscrepancy_lipschitz {μ ν : Measure R3}
    (hμ : HasFiniteCoulombEnergy μ) (hν : HasFiniteCoulombEnergy ν)
    {f : R3 → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K f)
    {S : ℝ} (hS : 0 < S) (hsupp : ∀ x : R3, S < ‖x‖ → f x = 0) :
    |∫ x : R3, f x ∂μ - ∫ x : R3, f x ∂ν| ≤
      Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) *
        Real.sqrt ((K : ℝ) ^ 2 * ((4 / 3 : ℝ) * Real.pi * S ^ 3)) := by
  have := hμ.isFinite
  have := hν.isFinite
  have hcomp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) S) fun x hx => by
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hx (hsupp x hnot)
  have htend : Filter.Tendsto (fun ε : ℝ => |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |∫ x : R3, f x ∂μ - ∫ x : R3, f x ∂ν|) :=
    ((tendsto_integral_heatSmooth_zero hlip.continuous hcomp).sub
      (tendsto_integral_heatSmooth_zero hlip.continuous hcomp)).abs
  have hle_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν| ≤
      Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) *
        Real.sqrt ((K : ℝ) ^ 2 * ((4 / 3 : ℝ) * Real.pi * S ^ 3)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    calc |∫ x : R3, heatSmooth ε f x ∂μ - ∫ x : R3, heatSmooth ε f x ∂ν|
        ≤ Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) * Real.sqrt (gradEnergy ε f) :=
          abs_integral_sub_heatSmooth_le hμ hν hlip.continuous hcomp hε
      _ ≤ Real.sqrt (coulombDiscrepancy μ ν / (4 * Real.pi)) *
            Real.sqrt ((K : ℝ) ^ 2 * ((4 / 3 : ℝ) * Real.pi * S ^ 3)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gradEnergy_le_lipschitz hlip hS hsupp hε)) (Real.sqrt_nonneg _)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact le_of_tendsto htend hle_ev

end ColdMeanField

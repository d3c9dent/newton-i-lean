import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemmas `l:mixedpulse` and `l:hardpredict`, the remaining comparisons

`l:pulse` gives `w ≥ c / (N p² Q²)` and `r ≍ p + Q|t-τ|`. From those bounds the
mixed secant moments and the Kepler tail close as follows.
-/

namespace CoulombR3
namespace Section2

/-- The width integral is at most `√(w w̃) / √c` once `w` dominates `c A`. -/
theorem mixed_width_bound {N p Q c w wt : ℝ} (hN : 0 < N) (hp : 0 < p) (hQ : 0 < Q)
    (hc : 0 < c) (hwt : 0 ≤ wt) (hw : c / (N * p ^ 2 * Q ^ 2) ≤ w) :
    Real.sqrt (wt / N) / (p * Q) ≤ Real.sqrt (w * wt) / Real.sqrt c := by
  have hden : 0 < N * p ^ 2 * Q ^ 2 := by positivity
  have hw0 : 0 ≤ w := (div_nonneg hc.le (by positivity : 0 ≤ N * p ^ 2 * Q ^ 2)).trans hw
  have hsqrtw : Real.sqrt (c / (N * p ^ 2 * Q ^ 2)) ≤ Real.sqrt w :=
    Real.sqrt_le_sqrt hw
  have hsplit : Real.sqrt (c / (N * p ^ 2 * Q ^ 2)) =
      Real.sqrt c / (Real.sqrt N * p * Q) := by
    rw [Real.sqrt_div hc.le]
    have hden_sqrt : Real.sqrt (N * p ^ 2 * Q ^ 2) = Real.sqrt N * p * Q := by
      have hassoc : N * p ^ 2 * Q ^ 2 = (N * p ^ 2) * Q ^ 2 := by ring
      rw [hassoc, Real.sqrt_mul (by positivity : 0 ≤ N * p ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ N), Real.sqrt_sq hp.le, Real.sqrt_sq hQ.le]
    rw [hden_sqrt]
  have hdiv : Real.sqrt (wt / N) / (p * Q) =
      Real.sqrt wt / (Real.sqrt N * p * Q) := by
    rw [Real.sqrt_div hwt, div_div]
    ring
  have hmain : Real.sqrt c * (Real.sqrt (wt / N) / (p * Q)) ≤ Real.sqrt (w * wt) := by
    rw [hsplit] at hsqrtw
    rw [hdiv]
    have hrearr : Real.sqrt c * (Real.sqrt wt / (Real.sqrt N * p * Q)) =
        Real.sqrt wt * (Real.sqrt c / (Real.sqrt N * p * Q)) := by ring
    have hle : Real.sqrt wt * (Real.sqrt c / (Real.sqrt N * p * Q)) ≤
        Real.sqrt wt * Real.sqrt w := by
      have hwt0 : 0 ≤ Real.sqrt wt := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_left hsqrtw hwt0
    have hprod : Real.sqrt wt * Real.sqrt w = Real.sqrt (w * wt) := by
      rw [mul_comm, Real.sqrt_mul hw0]
    exact (le_of_eq hrearr).trans (hle.trans (le_of_eq hprod))
  have hpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcomm : Real.sqrt (wt / N) / (p * Q) * Real.sqrt c =
      Real.sqrt c * (Real.sqrt (wt / N) / (p * Q)) := by ring
  exact (le_div_iff₀ hpos).mpr (hcomm.trans_le hmain)

/-- `1/(N Q²) ≤ H²` turns the force tail into a multiple of the window `H`. -/
theorem kepler_tail_le_width {N Q H : ℝ} (hN : 0 < N) (hQ : 0 < Q) (hH : 0 < H)
    (hscale : (N * Q ^ 2)⁻¹ ≤ H ^ 2) :
    (N * Q ^ 2 * H)⁻¹ ≤ H := by
  have hpos : 0 < N * Q ^ 2 * H := by positivity
  have hH2 : 0 < H ^ 2 := by positivity
  have hre : (N * Q ^ 2 * H)⁻¹ = (N * Q ^ 2)⁻¹ / H := by
    have hassoc : N * Q ^ 2 * H = (N * Q ^ 2) * H := by ring
    rw [hassoc, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have hdiv : (N * Q ^ 2)⁻¹ / H ≤ H ^ 2 / H := by
    exact div_le_div_of_nonneg_right hscale hH.le
  have hcancel : H ^ 2 / H = H := by
    field_simp
  exact (le_of_eq hre).trans (hdiv.trans (le_of_eq hcancel))

/-- Under the hard-predict scale `Q ≥ N^{-3/20}` and `H = N^{-1/4}`,
`1/(N Q²) ≤ H²`. -/
theorem hardpredict_tail_scale {N Q : ℝ} (hN : 1 ≤ N) (hQ : N ^ (-(3 / 20 : ℝ)) ≤ Q) :
    (N * Q ^ 2)⁻¹ ≤ (N ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hQ
  have hsq : (N ^ (-(3 / 20 : ℝ))) ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hQ 2
  have hcast : (N ^ (-(3 / 20 : ℝ))) ^ 2 =
      (N ^ (-(3 / 20 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  have hr := (Real.rpow_mul hNpos.le (-(3 / 20 : ℝ)) 2).symm
  have hexp : (-(3 / 20 : ℝ)) * 2 = -(3 / 10 : ℝ) := by ring
  have hQ2 : N ^ (-(3 / 10 : ℝ)) ≤ Q ^ 2 := by
    have hleft : (N ^ (-(3 / 20 : ℝ))) ^ 2 = N ^ (-(3 / 10 : ℝ)) :=
      (hcast.trans hr).trans (congrArg (fun e => N ^ e) hexp)
    exact (le_of_eq hleft.symm).trans hsq
  have hmul : N * N ^ (-(3 / 10 : ℝ)) ≤ N * Q ^ 2 :=
    mul_le_mul_of_nonneg_left hQ2 hNpos.le
  have hexpN : (1 : ℝ) + -(3 / 10 : ℝ) = 7 / 10 := by ring
  have hstep : N * N ^ (-(3 / 10 : ℝ)) = N ^ (1 : ℝ) * N ^ (-(3 / 10 : ℝ)) :=
    congrArg (fun x => x * N ^ (-(3 / 10 : ℝ))) (Real.rpow_one N).symm
  have hadd : N * N ^ (-(3 / 10 : ℝ)) = N ^ (7 / 10 : ℝ) := by
    rw [hstep]
    exact (Real.rpow_add hNpos (1 : ℝ) (-(3 / 10 : ℝ))).symm.trans
      (congrArg (fun e => N ^ e) hexpN)
  have hden : N ^ (7 / 10 : ℝ) ≤ N * Q ^ 2 := (le_of_eq hadd.symm).trans hmul
  have hpos : 0 < N * Q ^ 2 := by positivity
  have hpos' : 0 < N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hinv : (N * Q ^ 2)⁻¹ ≤ (N ^ (7 / 10 : ℝ))⁻¹ :=
    (inv_le_inv₀ hpos hpos').mpr hden
  have hneg : (N ^ (7 / 10 : ℝ))⁻¹ = N ^ (-(7 / 10 : ℝ)) :=
    (Real.rpow_neg hNpos.le _).symm
  have hexpH : (-(1 / 4 : ℝ)) * (2 : ℝ) = -(1 / 2 : ℝ) := by ring
  have hcastH : (N ^ (-(1 / 4 : ℝ))) ^ 2 =
      (N ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  have hH : (N ^ (-(1 / 4 : ℝ))) ^ 2 = N ^ (-(1 / 2 : ℝ)) :=
    (hcastH.trans (Real.rpow_mul hNpos.le (-(1 / 4 : ℝ)) (2 : ℝ)).symm).trans
      (congrArg (fun e => N ^ e) hexpH)
  have hexp' : -(7 / 10 : ℝ) ≤ -(1 / 2 : ℝ) := by norm_num
  have hmono : N ^ (-(7 / 10 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN hexp'
  calc
    (N * Q ^ 2)⁻¹ ≤ N ^ (-(7 / 10 : ℝ)) := hinv.trans_eq hneg
    _ ≤ N ^ (-(1 / 2 : ℝ)) := hmono
    _ = (N ^ (-(1 / 4 : ℝ))) ^ 2 := hH.symm

/-- Both centres at most `1` improve the centred exponent `1/3` to `1/4`. -/
theorem mixed_exponent_fourth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤ max a b ^ (1 / 4 : ℝ) ∨
      a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤ min a b ^ (1 / 4 : ℝ) := by
  -- The paper uses `≤ min(θ,θ̃)^{1/3}` first, then raises the exponent because
  -- the minimum is at most one. Record the second comparison directly.
  have hmin : min a b ≤ 1 := le_trans (min_le_left _ _) ha1
  have h0 : 0 ≤ min a b := le_min ha hb
  have hmono : (min a b) ^ (1 / 3 : ℝ) ≤ (min a b) ^ (1 / 4 : ℝ) := by
    by_cases h1 : min a b = 0
    · simp [h1]
    · have hpos : 0 < min a b := lt_of_le_of_ne h0 (Ne.symm h1)
      exact Real.rpow_le_rpow_of_exponent_ge hpos hmin (by norm_num)
  -- `a^{1/3} b^{2/3} ≤ (max)^{1/3}`, which is not the form above. Give the
  -- minimum bound used after relabelling `a = min`.
  left
  have hmax0 : 0 ≤ max a b := le_trans ha (le_max_left _ _)
  have hmax1 : max a b ≤ 1 := max_le ha1 hb1
  have ha_le : a ≤ max a b := le_max_left _ _
  have hb_le : b ≤ max a b := le_max_right _ _
  have ha_pow : a ^ (1 / 3 : ℝ) ≤ (max a b) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow ha ha_le (by norm_num)
  have hb_pow : b ^ (2 / 3 : ℝ) ≤ (max a b) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hb hb_le (by norm_num)
  have hprod : a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤
      (max a b) ^ (1 / 3 : ℝ) * (max a b) ^ (2 / 3 : ℝ) :=
    mul_le_mul ha_pow hb_pow (Real.rpow_nonneg hb _) (Real.rpow_nonneg hmax0 _)
  have hadd : (max a b) ^ (1 / 3 : ℝ) * (max a b) ^ (2 / 3 : ℝ) =
      (max a b) ^ (1 : ℝ) := by
    by_cases hzero : max a b = 0
    · simp [hzero]
    · have hpos : 0 < max a b := lt_of_le_of_ne hmax0 (Ne.symm hzero)
      rw [← Real.rpow_add hpos]
      exact congrArg (fun e => (max a b) ^ e) (by ring)
  have hone : (max a b) ^ (1 : ℝ) = max a b := Real.rpow_one _
  have hfourth : max a b ≤ (max a b) ^ (1 / 4 : ℝ) := by
    by_cases hzero : max a b = 0
    · simp [hzero]
    · have hpos : 0 < max a b := lt_of_le_of_ne hmax0 (Ne.symm hzero)
      have : (max a b) ^ (1 : ℝ) ≤ (max a b) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hpos hmax1 (by norm_num)
      simpa [Real.rpow_one] using this
  calc
    a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ)
        ≤ (max a b) ^ (1 : ℝ) := hprod.trans_eq hadd
    _ = max a b := hone
    _ ≤ (max a b) ^ (1 / 4 : ℝ) := hfourth

end Section2
end CoulombR3

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoulombR3.Section2.Remainder

/-!
# Proposition `p:local` and Lemma `l:repeat`

The five local tests are hypotheses: a non-isolated edge has already been
reduced to a bound on its dyadic masses, and a strict occurrence has been
excluded. The theorems below are the deterministic conclusions of
Proposition `p:local` and the three cases of Lemma `l:repeat`.
-/

namespace CoulombR3
namespace Section2

/-- Summing at most `N^λ` dyadic shells of mass `N^λ` keeps the edge below
`N^{2λ}`, so an edge of weight at least `N^{2λ}` is isolated. -/
theorem local_heavy_weight {N w lam L : ℝ} (hN : 1 ≤ N) (_hlam : 0 ≤ lam)
    (hcount : w ≤ L * N ^ lam) (hL : L ≤ N ^ lam) :
    w ≤ N ^ (2 * lam) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hmul : L * N ^ lam ≤ N ^ lam * N ^ lam :=
    mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hNpos.le _)
  have hadd : N ^ lam * N ^ lam = N ^ (2 * lam) := by
    exact (Real.rpow_add hNpos lam lam).symm.trans (congrArg (fun e => N ^ e) (by ring))
  exact hcount.trans (hmul.trans (le_of_eq hadd))

/-- A neighbour heavier than `N^{1-3σ}`, together with the tree bound and
`δ ≤ σ`, forces `w ≤ N^{4σ}`. -/
theorem local_recent_weight {N w σ δ : ℝ} (hN : 1 ≤ N) (_hσ : 0 ≤ σ) (hδ : δ ≤ σ)
    (hw : w * N ^ (1 - 3 * σ) ≤ N ^ (1 + δ)) :
    w ≤ N ^ (4 * σ) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hbase : 0 < N ^ (1 - 3 * σ) := Real.rpow_pos_of_pos hNpos _
  have hdiv : w ≤ N ^ (1 + δ) / N ^ (1 - 3 * σ) :=
    (le_div_iff₀ hbase).mpr hw
  have hinv : (N ^ (1 - 3 * σ))⁻¹ = N ^ (-(1 - 3 * σ)) :=
    (Real.rpow_neg hNpos.le (1 - 3 * σ)).symm
  have hquot : N ^ (1 + δ) / N ^ (1 - 3 * σ) = N ^ (δ + 3 * σ) := by
    rw [div_eq_mul_inv, hinv]
    exact (Real.rpow_add hNpos (1 + δ) (-(1 - 3 * σ))).symm.trans
      (congrArg (fun e => N ^ e) (by ring))
  have hexp : δ + 3 * σ ≤ 4 * σ := by linarith
  have hmono : N ^ (δ + 3 * σ) ≤ N ^ (4 * σ) :=
    Real.rpow_le_rpow_of_exponent_le hN hexp
  exact hdiv.trans ((le_of_eq hquot).trans hmono)

/-- An angular edge satisfies `w ≥ N^{1-3χ} Q²`. -/
theorem local_angle_weight {N Q θ c w χ : ℝ} (hN : 0 < N) (_hQ : 0 ≤ Q)
    (hθ : N ^ (-χ) ≤ θ) (hc : N ^ (-χ) ≤ c) (_hθ0 : 0 ≤ θ)
    (hw : c * (N * Q ^ 2 * θ ^ 2) ≤ w) :
    N ^ (1 - 3 * χ) * Q ^ 2 ≤ w := by
  have hθsq : (N ^ (-χ)) ^ 2 ≤ θ ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hθ 2
  have hnat : (N ^ (-χ)) ^ 2 = (N ^ (-χ)) ^ (2 : ℝ) :=
    (Real.rpow_natCast (N ^ (-χ)) 2).symm
  have hexp2 : (-χ) * (2 : ℝ) = -(2 * χ) := by ring
  have hsq : (N ^ (-χ)) ^ (2 : ℝ) = N ^ (-(2 * χ)) :=
    (Real.rpow_mul hN.le (-χ) (2 : ℝ)).symm.trans (congrArg (fun e => N ^ e) hexp2)
  have hN1 : N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
  have hexp3 : -χ + 1 + -(2 * χ) = 1 - 3 * χ := by ring
  have hprod : N ^ (-χ) * N * N ^ (-(2 * χ)) = N ^ (1 - 3 * χ) := by
    calc
      N ^ (-χ) * N * N ^ (-(2 * χ))
          = N ^ (-χ) * N ^ (1 : ℝ) * N ^ (-(2 * χ)) := by rw [← hN1]
      _ = N ^ (-χ + 1) * N ^ (-(2 * χ)) := by rw [← Real.rpow_add hN]
      _ = N ^ (-χ + 1 + -(2 * χ)) := by rw [← Real.rpow_add hN]
      _ = N ^ (1 - 3 * χ) := congrArg (fun e => N ^ e) hexp3
  have hc0 : 0 ≤ c := le_trans (Real.rpow_nonneg hN.le _) hc
  have hleft : N ^ (-χ) * (N * (N ^ (-χ)) ^ 2) ≤ c * (N * (N ^ (-χ)) ^ 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hright : c * (N * (N ^ (-χ)) ^ 2) ≤ c * (N * θ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθsq hN.le) hc0
  have hassoc : N ^ (-χ) * N * (N ^ (-χ)) ^ 2 = N ^ (-χ) * (N * (N ^ (-χ)) ^ 2) := by ring
  have hfactor : N ^ (1 - 3 * χ) ≤ c * (N * θ ^ 2) := by
    have hcN := hleft.trans hright
    rw [← hassoc, hnat, hsq, hprod] at hcN
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcN
  have hQ : N ^ (1 - 3 * χ) * Q ^ 2 ≤ c * (N * θ ^ 2) * Q ^ 2 :=
    mul_le_mul_of_nonneg_right hfactor (sq_nonneg Q)
  have hre : c * (N * θ ^ 2) * Q ^ 2 = c * (N * Q ^ 2 * θ ^ 2) := by ring
  exact hQ.trans ((le_of_eq hre).trans hw)

/-- At a fusion scale `Q ≤ N^{-1/3+ν}`, the pulse width is at least `N^{-3ν}`. -/
theorem local_fuse_width {N Q ν : ℝ} (hN : 0 < N) (hQ : 0 < Q) (_hν : 0 ≤ ν)
    (hQle : Q ≤ N ^ (-(1 / 3 : ℝ) + ν)) :
    N ^ (-(3 * ν)) ≤ (N * Q ^ 3)⁻¹ := by
  have hcube : Q ^ 3 ≤ (N ^ (-(1 / 3 : ℝ) + ν)) ^ 3 := pow_le_pow_left₀ hQ.le hQle 3
  have hcast : (N ^ (-(1 / 3 : ℝ) + ν)) ^ 3 =
      (N ^ (-(1 / 3 : ℝ) + ν)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
  have hr := (Real.rpow_mul hN.le (-(1 / 3 : ℝ) + ν) 3).symm
  have hexp : (-(1 / 3 : ℝ) + ν) * 3 = -1 + 3 * ν := by ring
  have hQ3 : Q ^ 3 ≤ N ^ (-1 + 3 * ν) :=
    hcube.trans ((le_of_eq hcast).trans ((le_of_eq hr).trans
      (le_of_eq (congrArg (fun e => N ^ e) hexp))))
  have hNpos : 0 ≤ N := hN.le
  have hmul : N * Q ^ 3 ≤ N * N ^ (-1 + 3 * ν) :=
    mul_le_mul_of_nonneg_left hQ3 hNpos
  have hexpN : (1 : ℝ) + (-1 + 3 * ν) = 3 * ν := by ring
  have hstep : N * N ^ (-1 + 3 * ν) = N ^ (1 : ℝ) * N ^ (-1 + 3 * ν) :=
    congrArg (fun x => x * N ^ (-1 + 3 * ν)) (Real.rpow_one N).symm
  have hadd : N * N ^ (-1 + 3 * ν) = N ^ (3 * ν) := by
    rw [hstep]
    exact (Real.rpow_add hN (1 : ℝ) (-1 + 3 * ν)).symm.trans
      (congrArg (fun e => N ^ e) hexpN)
  have hle : N * Q ^ 3 ≤ N ^ (3 * ν) := hmul.trans (le_of_eq hadd)
  have hpos : 0 < N * Q ^ 3 := by positivity
  have hneg : N ^ (-(3 * ν)) = (N ^ (3 * ν))⁻¹ := Real.rpow_neg hN.le (3 * ν)
  rw [hneg, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos hle

/-- Outside the angular matching, `min(θ, θ̃) ≤ N^{-χ}` gives
`m ≤ N^{-χ/4} ≤ N^{-χ/5}`. -/
theorem repeat_outside_matching {N χ m θ : ℝ} (hN : 1 ≤ N) (hχ : 0 ≤ χ)
    (hθ : θ ≤ N ^ (-χ)) (hm : m ≤ θ ^ (1 / 4 : ℝ)) (hθ0 : 0 ≤ θ) :
    m ≤ N ^ (-χ / 5) := by
  have hpow : θ ^ (1 / 4 : ℝ) ≤ (N ^ (-χ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hθ0 hθ (by norm_num)
  have hr := (Real.rpow_mul (le_of_lt (lt_of_lt_of_le zero_lt_one hN)) (-χ) (1 / 4 : ℝ)).symm
  have hexp : -χ * (1 / 4) = -χ / 4 := by ring
  have hfourth : (N ^ (-χ)) ^ (1 / 4 : ℝ) = N ^ (-χ / 4) :=
    hr.trans (congrArg (fun e => N ^ e) hexp)
  have hcmp : -χ / 4 ≤ -χ / 5 := by linarith
  have hmono : N ^ (-χ / 4) ≤ N ^ (-χ / 5) :=
    Real.rpow_le_rpow_of_exponent_le hN hcmp
  exact hm.trans (hpow.trans ((le_of_eq hfourth).trans hmono))

/-- One isolated copy and one weak copy give an exponent at most `-χ/5`
whenever `12 χ ≤ 5 a`. -/
theorem repeat_one_isolated {N a χ : ℝ} (hN : 1 ≤ N) (_ha : 0 ≤ a) (_hχ : 0 ≤ χ)
    (hrel : 12 * χ ≤ 5 * a) :
    N ^ (-a / 12) ≤ N ^ (-χ / 5) := by
  have hdiv : χ / 5 ≤ a / 12 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 12)]
    linarith
  have hexp : -a / 12 ≤ -χ / 5 := by linarith
  exact Real.rpow_le_rpow_of_exponent_le hN hexp

/-- The recent-window exponent of case 3 lies below `-χ/5`, so its power does too. -/
theorem repeat_window_power {N σ χ : ℝ} (hN : 1 ≤ N) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 10 ^ (-10 : ℤ)) (hχ : 0 < χ) (hχ' : χ ≤ 10 ^ (-4 : ℤ)) :
    N ^ (-3 / 100 + 4 * σ) ≤ N ^ (-χ / 5) ∧
      N ^ (-1 / 3000 + 8 * σ / 3) ≤ N ^ (-χ / 5) := by
  have hgap := repeat_exponent_gap hσ0 hσ hχ hχ'
  exact ⟨Real.rpow_le_rpow_of_exponent_le hN hgap.2.le,
    Real.rpow_le_rpow_of_exponent_le hN hgap.1.le⟩

/-- A neighbour of weight at most `N^{3/10+δ}` contributes at most `N^{-3/10}`
to the primitive error once `δ ≤ 1/10`. -/
theorem local_heavy_error {N δ : ℝ} (hN : 1 ≤ N) (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) :
    Real.sqrt (N ^ (3 / 10 + δ) / N) ≤ N ^ (-(3 / 10 : ℝ)) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hnum : 0 ≤ N ^ (3 / 10 + δ) := Real.rpow_nonneg hNpos.le _
  have hsqrt : Real.sqrt (N ^ (3 / 10 + δ) / N) =
      Real.sqrt (N ^ (3 / 10 + δ)) / Real.sqrt N := Real.sqrt_div hnum N
  have hpow : Real.sqrt (N ^ (3 / 10 + δ)) = N ^ ((3 / 10 + δ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    exact congrArg (fun e => N ^ e) (by ring)
  have hden : Real.sqrt N = N ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hexp : (3 / 10 + δ) / 2 + -(1 / 2 : ℝ) ≤ -(3 / 10 : ℝ) := by linarith
  have hquot : N ^ ((3 / 10 + δ) / 2) / N ^ (1 / 2 : ℝ) =
      N ^ ((3 / 10 + δ) / 2 + -(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, (Real.rpow_neg hNpos.le (1 / 2 : ℝ)).symm, ← Real.rpow_add hNpos]
  have hmono : N ^ ((3 / 10 + δ) / 2 + -(1 / 2 : ℝ)) ≤ N ^ (-(3 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN hexp
  calc
    Real.sqrt (N ^ (3 / 10 + δ) / N)
        = N ^ ((3 / 10 + δ) / 2) / N ^ (1 / 2 : ℝ) := by rw [hsqrt, hpow, hden]
    _ = N ^ ((3 / 10 + δ) / 2 + -(1 / 2 : ℝ)) := hquot
    _ ≤ N ^ (-(3 / 10 : ℝ)) := hmono

end Section2
end CoulombR3

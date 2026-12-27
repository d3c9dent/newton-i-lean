import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Zify

/-!
# Sections 2.4–2.11: deterministic cores

The N-body probability space, the encounter ODEs, and the pin integrals stay out of
this file. The theorems below are the comparisons those subsections use after the
weights, ranks, and tree combinatorics have been reduced to inequalities.

* `s:local` — a heavy edge forces its neighbours below `N^{3/10+δ}`, and the
  angular and fusion scales compare as in Proposition `p:local`.
* `s:pack` — the path-counting recurrence, the excess-degree split, and the
  threshold `K(n,M₀)` of Lemma `l:pack`.
* `s:rough` — the pin scales `H`, `η`, and `δ`.
* `s:pressure` — stamp-mass capacity, the tail exponent, and the slope of `t_j`.
* `s:dominant` — the geometric series of completed pieces and the penalty that
  removes `e^{-S}` from a bounded tree.
* `s:reduce` — the size and negative-contribution bounds in Lemma `l:grow`, and
  the omission budget in Proposition `p:reduce`.
-/

open scoped BigOperators

namespace CoulombR3
namespace Section2

theorem eventually_const_mul_rpow_le {μ ν C : ℝ} (hμν : μ < ν) (_hC : 0 ≤ C) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → C * N ^ μ ≤ N ^ ν := by
  have hδ : 0 < ν - μ := sub_pos.mpr hμν
  have hEv := (tendsto_rpow_atTop hδ).eventually_ge_atTop (C + 1)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N1, hN1⟩ := hEv
  refine ⟨max 1 N1, le_max_left _ _, ?_⟩
  intro N hN
  have hN1le : N1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hN)
  have hpow : C + 1 ≤ N ^ (ν - μ) := by simpa using hN1 N hN1le
  have hstep : C * N ^ μ ≤ (C + 1) * N ^ μ := by
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN0.le _)
  have hstep' : (C + 1) * N ^ μ ≤ N ^ (ν - μ) * N ^ μ := by
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hN0.le _)
  have hadd : N ^ (ν - μ) * N ^ μ = N ^ ν := by
    exact (Real.rpow_add hN0 _ _).symm.trans (congrArg (fun e => N ^ e) (by ring))
  exact hstep.trans (hstep'.trans (le_of_eq hadd))

/-! ## 2.4 Local tests -/

/-- `w_e > N^{7/10}` and `w_e w_f ≤ N^{1+δ}` give `w_f ≤ N^{3/10+δ}`. -/
theorem local_neighbor_of_heavy {N we wf δ : ℝ} (hN : 1 < N)
    (hwe : N ^ (7 / 10 : ℝ) < we) (hwf : 0 ≤ wf)
    (htree : we * wf ≤ N ^ (1 + δ)) :
    wf ≤ N ^ (3 / 10 + δ) := by
  by_cases h0 : wf = 0
  · simpa [h0] using Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (3 / 10 + δ)
  · have hwfpos : 0 < wf := lt_of_le_of_ne hwf (Ne.symm h0)
    have hNpos : 0 < N := by linarith
    have hbase : 0 < N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hmul : N ^ (7 / 10 : ℝ) * wf < we * wf :=
      mul_lt_mul_of_pos_right hwe hwfpos
    have hlt : N ^ (7 / 10 : ℝ) * wf < N ^ (1 + δ) := hmul.trans_le htree
    have hcomm : wf * N ^ (7 / 10 : ℝ) = N ^ (7 / 10 : ℝ) * wf := mul_comm _ _
    have hdiv : wf < N ^ (1 + δ) / N ^ (7 / 10 : ℝ) :=
      (lt_div_iff₀ hbase).mpr (hcomm.trans_lt hlt)
    have hpow : N ^ (1 + δ) / N ^ (7 / 10 : ℝ) = N ^ (3 / 10 + δ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
      exact congrArg (fun e => N ^ e) (by ring)
    exact le_of_lt (hdiv.trans_eq hpow)

/-- The neighbour square root is at most `N^{-3/10}` once `δ ≤ 1/10`. -/
theorem local_neighbor_sqrt {N wf δ : ℝ} (hN : 1 < N) (hδ : δ ≤ 1 / 10)
    (_hwf : 0 ≤ wf) (hbound : wf ≤ N ^ (3 / 10 + δ)) :
    Real.sqrt (wf / N) ≤ N ^ (-(3 / 10 : ℝ)) := by
  have hNpos : 0 < N := by linarith
  have hre : N ^ (3 / 10 + δ) / N = N ^ (3 / 10 + δ - 1) := by
    have hneg : N ^ (-1 : ℝ) = N⁻¹ := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_one]
    rw [div_eq_mul_inv, ← hneg]
    exact (Real.rpow_add hNpos _ _).symm.trans (congrArg (fun e => N ^ e) (by ring))
  have hdiv : wf / N ≤ N ^ (3 / 10 + δ - 1) := by
    exact (div_le_div_of_nonneg_right hbound hNpos.le).trans (le_of_eq hre)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  have hhalf : Real.sqrt (N ^ (3 / 10 + δ - 1)) = N ^ ((3 / 10 + δ - 1) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact ((Real.rpow_mul hNpos.le (3 / 10 + δ - 1) (1 / 2)).symm).trans
      (congrArg (fun e => N ^ e) (by ring))
  have hexp : (3 / 10 + δ - 1) / 2 ≤ -(3 / 10 : ℝ) := by linarith
  have hmono : N ^ ((3 / 10 + δ - 1) / 2) ≤ N ^ (-(3 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) hexp
  exact (hsqrt.trans (le_of_eq hhalf)).trans hmono

/-- `O(log N)` dyadic shells of height `N^lam` are absorbed by `N^{2lam}`. -/
theorem eventually_dyadic_mass {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      C * Real.log N * N ^ lam ≤ N ^ (2 * lam) := by
  have hε : 0 < lam / 2 := by linarith
  have hthree : lam / 2 + lam < 2 * lam := by linarith
  have hC' : 0 ≤ C * (2 / lam) := by positivity
  obtain ⟨N1, _, hpow⟩ :=
    eventually_const_mul_rpow_le (μ := lam / 2 + lam) (ν := 2 * lam) hthree hC'
  refine ⟨max N1 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro N hN
  have hN1le : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog : Real.log N ≤ N ^ (lam / 2) / (lam / 2) := Real.log_le_rpow_div hNpos.le hε
  have hconst : C * (N ^ (lam / 2) / (lam / 2)) = (C * (2 / lam)) * N ^ (lam / 2) := by
    field_simp [hε.ne']
  have hlog' : C * Real.log N ≤ C * (N ^ (lam / 2) / (lam / 2)) :=
    mul_le_mul_of_nonneg_left hlog hC
  have hmul : C * Real.log N * N ^ lam ≤
      C * (N ^ (lam / 2) / (lam / 2)) * N ^ lam :=
    mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg hNpos.le _)
  have hassoc : C * (N ^ (lam / 2) / (lam / 2)) * N ^ lam =
      (C * (2 / lam)) * N ^ (lam / 2 + lam) := by
    rw [hconst, mul_assoc, ← Real.rpow_add hNpos]
  exact hmul.trans (le_of_eq hassoc) |>.trans (hpow N hN1le)

/-- `h = (N Q³ θ)⁻¹ ≤ N^{-3ν+χ}` when `Q ≥ N^{-1/3+ν}` and `θ ≥ N^{-χ}`. -/
theorem angle_width_upper {N Q θ ν χ : ℝ} (hN : 0 < N)
    (hQ : N ^ (-(1 / 3 : ℝ) + ν) ≤ Q) (hθ : N ^ (-χ) ≤ θ) :
    1 / (N * Q ^ 3 * θ) ≤ N ^ (-(3 * ν) + χ) := by
  have hQ0 : 0 ≤ Q := le_trans (Real.rpow_nonneg hN.le _) hQ
  have hθ0 : 0 ≤ θ := le_trans (Real.rpow_nonneg hN.le _) hθ
  have hcube : N ^ (-1 + 3 * ν) ≤ Q ^ 3 := by
    have hr := Real.rpow_mul hN.le (-(1 / 3 : ℝ) + ν) 3
    have hexp : (-(1 / 3 : ℝ) + ν) * 3 = -1 + 3 * ν := by ring
    have hleft : N ^ (-1 + 3 * ν) = (N ^ (-(1 / 3 : ℝ) + ν)) ^ (3 : ℝ) := by
      exact (congrArg (fun e => N ^ e) hexp.symm).trans hr
    have hmono : (N ^ (-(1 / 3 : ℝ) + ν)) ^ (3 : ℝ) ≤ Q ^ (3 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hN.le _) hQ (by norm_num)
    have hnat : Q ^ (3 : ℝ) = Q ^ 3 := Real.rpow_natCast Q 3
    exact (le_of_eq hleft).trans (hmono.trans (le_of_eq hnat))
  have hNθ : N * N ^ (-1 + 3 * ν) * N ^ (-χ) = N ^ (3 * ν - χ) := by
    have h1 := Real.rpow_add hN 1 (-1 + 3 * ν)
    rw [Real.rpow_one] at h1
    have h2 := Real.rpow_add hN (1 + (-1 + 3 * ν)) (-χ)
    calc
      N * N ^ (-1 + 3 * ν) * N ^ (-χ) = N ^ (1 + (-1 + 3 * ν)) * N ^ (-χ) := by rw [h1]
      _ = N ^ (1 + (-1 + 3 * ν) + -χ) := h2.symm
      _ = N ^ (3 * ν - χ) := congrArg (fun e => N ^ e) (by ring)
  have hmass : N ^ (3 * ν - χ) ≤ N * Q ^ 3 * θ := by
    have hlow : N * N ^ (-1 + 3 * ν) ≤ N * Q ^ 3 :=
      mul_le_mul_of_nonneg_left hcube hN.le
    have hboth : N * N ^ (-1 + 3 * ν) * N ^ (-χ) ≤ N * Q ^ 3 * θ :=
      mul_le_mul hlow hθ (Real.rpow_nonneg hN.le _) (by positivity)
    exact (le_of_eq hNθ.symm).trans hboth
  have hposMass : 0 < N ^ (3 * ν - χ) := Real.rpow_pos_of_pos hN _
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hQ
  have hθpos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hθ
  have hposDen : 0 < N * Q ^ 3 * θ := mul_pos (mul_pos hN (pow_pos hQpos 3)) hθpos
  have hrec : 1 / (N * Q ^ 3 * θ) ≤ 1 / N ^ (3 * ν - χ) :=
    one_div_le_one_div_of_le hposMass hmass
  have hneg : 1 / N ^ (3 * ν - χ) = N ^ (-(3 * ν) + χ) := by
    rw [div_eq_mul_inv, one_mul, ← Real.rpow_neg hN.le]
    exact congrArg (fun e => N ^ e) (by ring)
  exact hrec.trans (le_of_eq hneg)

/-- A fusion-scale neighbour is at most `N^{1/3-ρ/2}`. -/
theorem fuse_neighbor_upper {N Q ρ ν : ℝ} (hN : 1 ≤ N) (hν : 0 ≤ ν)
    (hQ : 0 ≤ Q) (hQle : Q ≤ N ^ (-(1 / 3 : ℝ) + ν)) (hρ : 5 * ν ≤ ρ / 2) :
    N ^ (1 - ρ) * Q ^ 2 ≤ N ^ (1 / 3 - ρ / 2) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsq : Q ^ 2 ≤ N ^ (-(2 / 3 : ℝ) + 2 * ν) := by
    have hnat : Q ^ 2 ≤ (N ^ (-(1 / 3 : ℝ) + ν)) ^ 2 :=
      pow_le_pow_left₀ hQ hQle 2
    have hcast : (N ^ (-(1 / 3 : ℝ) + ν)) ^ 2 =
        (N ^ (-(1 / 3 : ℝ) + ν)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    have hr := (Real.rpow_mul hNpos.le (-(1 / 3 : ℝ) + ν) 2).symm
    have hexp : (-(1 / 3 : ℝ) + ν) * 2 = -(2 / 3 : ℝ) + 2 * ν := by ring
    exact hnat.trans ((le_of_eq hcast).trans ((le_of_eq hr).trans
      (le_of_eq (congrArg (fun e => N ^ e) hexp))))
  have hmul : N ^ (1 - ρ) * Q ^ 2 ≤ N ^ (1 - ρ) * N ^ (-(2 / 3 : ℝ) + 2 * ν) :=
    mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hNpos.le _)
  have hadd : N ^ (1 - ρ) * N ^ (-(2 / 3 : ℝ) + 2 * ν) =
      N ^ (1 / 3 - ρ + 2 * ν) := by
    exact (Real.rpow_add hNpos _ _).symm.trans (congrArg (fun e => N ^ e) (by ring))
  have hexp : 1 / 3 - ρ + 2 * ν ≤ 1 / 3 - ρ / 2 := by linarith
  have hmonoN : N ^ (1 / 3 - ρ + 2 * ν) ≤ N ^ (1 / 3 - ρ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN hexp
  exact hmul.trans ((le_of_eq hadd).trans hmonoN)

/-- With the paper's smallness of `σ` and `χ`, both repeat-encounter exponents
lie strictly below `-χ/5`. -/
theorem repeat_exponent_gap {σ χ : ℝ} (_hσ : 0 ≤ σ) (hσ' : σ ≤ 10 ^ (-10 : ℤ))
    (hχ : 0 < χ) (hχ' : χ ≤ 10 ^ (-4 : ℤ)) :
    -1 / 3000 + 8 * σ / 3 < -χ / 5 ∧ -3 / 100 + 4 * σ < -χ / 5 := by
  have hσnum : (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 := by norm_num
  have hχnum : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
  rw [hσnum] at hσ'
  rw [hχnum] at hχ'
  constructor
  · nlinarith [hσ', hχ, hχ']
  · nlinarith [hσ', hχ, hχ']

/-! ## 2.5 Packing -/

/-- `A = 1 + 299² M₀`, the path-counting base of Lemma `l:pack`. -/
def packA (M0 : ℕ) : ℕ := 1 + 299 ^ 2 * M0

/-- One direct edge plus the nondirect paths is at most `A^{j-1}`. -/
theorem pack_path_recurrence (A j : ℕ) (hA : 1 ≤ A) (hj : 2 ≤ j) :
    1 + (A - 1) * A ^ (j - 2) ≤ A ^ (j - 1) := by
  have hsplit : A * A ^ (j - 2) = A ^ (j - 2) + (A - 1) * A ^ (j - 2) := by
    have hA' : A = 1 + (A - 1) := by omega
    calc
      A * A ^ (j - 2) = (1 + (A - 1)) * A ^ (j - 2) :=
        congrArg (fun a => a * A ^ (j - 2)) hA'
      _ = A ^ (j - 2) + (A - 1) * A ^ (j - 2) := by ring
  have hpow : A ^ (j - 1) = A * A ^ (j - 2) := by
    have hj' : j - 1 = (j - 2) + 1 := by omega
    rw [hj', Nat.pow_succ, mul_comm]
  have hone : 1 ≤ A ^ (j - 2) := Nat.one_le_pow _ _ hA
  omega

/-- If `m - n + 1` balls had excess at least `4`, the leaf bound `2m - 1` fails. -/
theorem pack_excess_split (m n : ℕ) (hn : 1 ≤ n) (hm : 2 * n ≤ m) :
    2 * m - 1 < 4 * (m - n + 1) := by omega

/-- Selecting a vertex of degree at most `2` from `≥ 6n` centres keeps `≥ 2n`. -/
theorem pack_independent_size (n s : ℕ) (hs : 6 * n ≤ s) : 2 * n ≤ s / 3 := by
  have hdiv : 6 * n / 3 ≤ s / 3 := Nat.div_le_div_right hs
  have hsix : 6 * n / 3 = 2 * n := by omega
  omega

/-- `K(n,M₀) = 1 + 300 n A^{299} + \binom{6n}{2} A^{256}`. -/
def packK (n M0 : ℕ) : ℕ :=
  1 + 300 * n * packA M0 ^ 299 + Nat.choose (6 * n) 2 * packA M0 ^ 256

/-! ## 2.6 Rough scales -/

noncomputable def roughH (N : ℝ) : ℝ := N ^ (-(1 / 4 : ℝ))

noncomputable def roughEta (N : ℝ) : ℝ := N ^ (-(1 / 20 : ℝ))

noncomputable def roughDelta (N : ℝ) : ℝ := N ^ (-(1 / 3000 : ℝ))

theorem rough_scale_order {N : ℝ} (hN : 1 < N) :
    roughH N < roughEta N ∧ roughEta N < roughDelta N ∧ roughDelta N < 1 := by
  have h1 : (1 : ℝ) ≤ N := by linarith
  have hH : -(1 / 4 : ℝ) < -(1 / 20 : ℝ) := by norm_num
  have hE : -(1 / 20 : ℝ) < -(1 / 3000 : ℝ) := by norm_num
  have hD : -(1 / 3000 : ℝ) < 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hN hH
  · exact Real.rpow_lt_rpow_of_exponent_lt hN hE
  · rw [show (1 : ℝ) = N ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt hN hD

/-! ## 2.8 Rank thresholds -/

/-- A median allocation of `q ≥ 3` stamps fits inside capacity `q - 2`. -/
theorem stamp_half_le_excess (q : ℕ) (hq : 3 ≤ q) : q / 2 ≤ q - 2 := by omega

/-- Opposite branch masses multiply to at least `d²/8`. -/
theorem split_square_gap {d x1 x2 : ℝ} (hd : 0 ≤ d) (hsum : x1 + x2 = d)
    (h1 : d / 4 ≤ x1) (h2 : d / 4 ≤ x2) :
    d ^ 2 - x1 ^ 2 - x2 ^ 2 ≥ d ^ 2 / 8 := by
  have hcross : d ^ 2 - x1 ^ 2 - x2 ^ 2 = 2 * x1 * x2 := by
    calc
      d ^ 2 - x1 ^ 2 - x2 ^ 2 = (x1 + x2) ^ 2 - x1 ^ 2 - x2 ^ 2 := by rw [hsum]
      _ = 2 * x1 * x2 := by ring
  have hx1 : 0 ≤ x1 := by linarith
  have hprod : d / 4 * (d / 4) ≤ x1 * x2 := mul_le_mul h1 h2 (by linarith) hx1
  have htwo : 2 * (d / 4 * (d / 4)) ≤ 2 * (x1 * x2) :=
    mul_le_mul_of_nonneg_left hprod (by norm_num)
  have h8 : 2 * (d / 4 * (d / 4)) = d ^ 2 / 8 := by ring
  linarith [hcross, htwo, h8]

/-- The proved tail `N^{4-D²/8}` is stronger than the stated `N^{4-D²/100}`. -/
theorem tail_exponent_stronger {R D N : ℝ} (hR : 0 ≤ R) (_hD : 0 ≤ D) (hN : 1 ≤ N) :
    (R + 1) ^ 2 * N ^ (4 - D ^ 2 / 8) ≤ (R + 1) ^ 2 * N ^ (4 - D ^ 2 / 100) := by
  have hexp : 4 - D ^ 2 / 8 ≤ 4 - D ^ 2 / 100 := by nlinarith
  have hpow : N ^ (4 - D ^ 2 / 8) ≤ N ^ (4 - D ^ 2 / 100) :=
    Real.rpow_le_rpow_of_exponent_le hN hexp
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

noncomputable def rankXi : ℝ := 10 ^ (-(6 : ℤ))

theorem rankXi_lt_inv_sixty : rankXi < 1 / 60 := by
  unfold rankXi
  norm_num

theorem rank_slope_negative {x : ℝ} (hx : 1 ≤ x) :
    rankXi - (1 / 3) * (1 / 20 + rankXi * Real.log x) < 0 := by
  have hξ : rankXi < 1 / 60 := rankXi_lt_inv_sixty
  have hξ0 : 0 ≤ rankXi := by unfold rankXi; positivity
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

theorem fiveK_above_minus_ten : -1 / 20 - rankXi * Real.log 5 > -1 / 10 := by
  have hlog : Real.log 5 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hξ0 : 0 ≤ rankXi := by unfold rankXi; positivity
  have hprod : rankXi * Real.log 5 ≤ rankXi * 4 :=
    mul_le_mul_of_nonneg_left hlog hξ0
  have hsmall : rankXi * 4 < 1 / 20 := by
    unfold rankXi
    norm_num
  linarith

/-! ## 2.9 Small trees -/

theorem geometric_half_sum_le (n : ℕ) :
    ∑ q ∈ Finset.range n, (1 / 2 : ℝ) ^ q ≤ 2 := by
  have hne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [geom_sum_eq hne]
  have hrewrite : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    ring
  rw [hrewrite]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

theorem geometric_sum_le_two {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 2) (n : ℕ) :
    ∑ q ∈ Finset.range n, ρ ^ q ≤ 2 := by
  have hterm : ∀ q ∈ Finset.range n, ρ ^ q ≤ (1 / 2 : ℝ) ^ q := by
    intro q _
    exact pow_le_pow_left₀ hρ hρ' q
  exact (Finset.sum_le_sum hterm).trans (geometric_half_sum_le n)

/-- For large `B` and `L = log N`, the penalty on a tree of size `k` is at most `δ L`. -/
theorem penalty_exponent_le {k c B δ L : ℝ} (_hk : 0 ≤ k) (hc : 0 < c) (hB : 0 < B)
    (_hδ : 0 < δ) (hL : 0 < L) (hB' : 8 * k ^ 2 ≤ δ * B ^ 2)
    (hL' : 2 * k ^ 2 ≤ δ * c ^ 2 * L ^ 2) :
    k ^ 2 / (c ^ 2 * L) + 4 * L * k ^ 2 / B ^ 2 ≤ δ * L := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hden1 : 0 < c ^ 2 * L := by positivity
  have hden2 : 0 < B ^ 2 := by positivity
  have h1 : k ^ 2 / (c ^ 2 * L) ≤ δ * L / 2 := by
    rw [div_le_iff₀ hden1]
    have hright : δ * L / 2 * (c ^ 2 * L) = δ * c ^ 2 * L ^ 2 / 2 := by ring
    linarith [hL', hright]
  have h2 : 4 * L * k ^ 2 / B ^ 2 ≤ δ * L / 2 := by
    rw [div_le_iff₀ hden2]
    have hright : δ * L / 2 * B ^ 2 = δ * L * B ^ 2 / 2 := by ring
    have hmul : 4 * L * k ^ 2 ≤ δ * L * B ^ 2 / 2 := by
      have hL0 : 0 ≤ L := hL.le
      have hscale : 4 * k ^ 2 ≤ δ * B ^ 2 / 2 := by linarith
      have hmul' := mul_le_mul_of_nonneg_left hscale hL0
      linarith
    linarith
  linarith

/-! ## 2.11 Enlargement and reduction -/

/-- Edge count through a rank stop or a vertex stop, before taking the ceiling. -/
theorem grow_edge_bound (G kMax extra : ℕ) :
    (kMax + 2) + (G + 1) * kMax + (G + 1) + extra ≤
      (G + 4) * (kMax + 2) + extra := by
  zify
  ring_nf
  omega

def kLim (G kMax extra : ℕ) : ℕ := (G + 4) * (kMax + 2) + extra

theorem grow_edge_le_kLim (G kMax extra : ℕ) :
    (kMax + 2) + (G + 1) * kMax + (G + 1) + extra ≤ kLim G kMax extra :=
  grow_edge_bound G kMax extra

/-- The negative contribution added while enlarging stays below `3/2`. -/
theorem grow_negative_contribution {G : ℕ} {α : ℝ} (_hα : 0 ≤ α)
    (hα' : 400 * ((G + 1 : ℝ) ^ 3) * α < 3 / 10) :
    6 / 5 + 400 * ((G + 1 : ℝ) ^ 3) * α < 3 / 2 := by
  linarith

/-- Edges touching the root or a branch vertex are at most `6d`. -/
theorem core_set_aside (d : ℕ) (hd : 1 ≤ d) : 3 * (2 * d - 1) + 2 ≤ 6 * d := by omega

/-- A component of cycle rank `g < G` has omission budget strictly below `2G`. -/
theorem omission_budget (g G : ℕ) (hg : g < G) : 2 * g < 2 * G := by omega

end Section2
end CoulombR3

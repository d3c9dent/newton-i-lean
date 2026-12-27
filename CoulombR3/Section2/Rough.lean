import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoulombR3.Section2.Remainder

/-!
# Proposition `p:rough`: the volume costs

`d₀ = 10^{-5}`. With `δ = N^{-1/3000}` and `η = δ^{150}`, both the short-cycle
cost `δ + η δ^{-5}` and the long-path costs `δ` and `η² δ^{-40}` are at most a
constant times `δ^{1/2}`. Raising to the `j` groups kept by Lemma `l:pack`
produces a factor at most `N^{-d₀ j}`.
-/

namespace CoulombR3
namespace Section2

/-- The absolute decay in Proposition `p:rough`. -/
noncomputable def roughD0 : ℝ := (10 : ℝ) ^ (-5 : ℤ)

theorem roughD0_eq : roughD0 = 1 / 100000 := by
  unfold roughD0
  norm_num

/-- `η = δ^{150}` makes the short-cycle cost at most `2 δ^{1/3}`. -/
theorem rough_short_cost {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ + δ ^ (150 : ℝ) * δ ^ (-5 : ℝ) ≤ 2 * δ ^ (1 / 3 : ℝ) := by
  have hmul : δ ^ (150 : ℝ) * δ ^ (-5 : ℝ) = δ ^ (145 : ℝ) :=
    (Real.rpow_add hδ (150 : ℝ) (-5 : ℝ)).symm.trans
      (congrArg (fun e => δ ^ e) (by ring))
  have h145 : δ ^ (145 : ℝ) ≤ δ ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hone : δ ^ (1 : ℝ) = δ := Real.rpow_one δ
  have hthird : δ ^ (1 : ℝ) ≤ δ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have h145' : δ ^ (145 : ℝ) ≤ δ := h145.trans (le_of_eq hone)
  have hδ' : δ ≤ δ ^ (1 / 3 : ℝ) := (le_of_eq hone.symm).trans hthird
  calc
    δ + δ ^ (150 : ℝ) * δ ^ (-5 : ℝ) = δ + δ ^ (145 : ℝ) := by rw [hmul]
    _ = δ ^ (145 : ℝ) + δ := by ring
    _ ≤ δ + δ := add_le_add_left h145' δ
    _ = 2 * δ := by ring
    _ ≤ 2 * δ ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hδ' (by norm_num)

/-- A good cut costs at most `δ^{1/2}`, and so does a bad cut. -/
theorem rough_cut_cost {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ≤ δ ^ (1 / 2 : ℝ) ∧
      (δ ^ (150 : ℝ)) ^ 2 * δ ^ (-40 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
  have hbad : δ ^ (1 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hbad' : δ ≤ δ ^ (1 / 2 : ℝ) := by simpa [Real.rpow_one] using hbad
  have hη : (δ ^ (150 : ℝ)) ^ (2 : ℝ) = δ ^ (300 : ℝ) :=
    (Real.rpow_mul hδ.le (150 : ℝ) 2).symm.trans
      (congrArg (fun e => δ ^ e) (by ring))
  have hηnat : (δ ^ (150 : ℝ)) ^ 2 = (δ ^ (150 : ℝ)) ^ (2 : ℝ) :=
    (Real.rpow_natCast _ 2).symm
  have hgood : δ ^ (300 : ℝ) * δ ^ (-40 : ℝ) = δ ^ (260 : ℝ) :=
    (Real.rpow_add hδ (300 : ℝ) (-40 : ℝ)).symm.trans
      (congrArg (fun e => δ ^ e) (by ring))
  have h260 : δ ^ (260 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  refine ⟨hbad', ?_⟩
  calc
    (δ ^ (150 : ℝ)) ^ 2 * δ ^ (-40 : ℝ)
        = δ ^ (300 : ℝ) * δ ^ (-40 : ℝ) := by rw [hηnat, hη]
    _ = δ ^ (260 : ℝ) := hgood
    _ ≤ δ ^ (1 / 2 : ℝ) := h260

/-- `δ^{j/2} = N^{-j/6000} ≤ N^{-d₀ j}`. -/
theorem rough_groups_decay {N : ℝ} {j : ℕ} (hN : 1 ≤ N) :
    (roughDelta N) ^ ((j : ℝ) / 2) ≤ N ^ (-roughD0 * j) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hδ : roughDelta N = N ^ (-(1 / 3000 : ℝ)) := rfl
  have hpow : (N ^ (-(1 / 3000 : ℝ))) ^ ((j : ℝ) / 2) =
      N ^ (-(1 / 3000 : ℝ) * ((j : ℝ) / 2)) :=
    (Real.rpow_mul hNpos.le (-(1 / 3000 : ℝ)) ((j : ℝ) / 2)).symm
  have hexp : -(1 / 3000 : ℝ) * ((j : ℝ) / 2) = -((j : ℝ) / 6000) := by ring
  have hd0 : roughD0 = 1 / 100000 := roughD0_eq
  have hcmp : -((j : ℝ) / 6000) ≤ -roughD0 * j := by
    rw [hd0]
    have hj : (0 : ℝ) ≤ j := by positivity
    have h6000 : (6000 : ℝ) * (1 / 100000) ≤ 1 := by norm_num
    have : (j : ℝ) / 6000 ≥ (1 / 100000) * j := by
      rw [div_eq_mul_inv, mul_comm (1 / 100000)]
      have hpos : (0 : ℝ) < 6000 := by norm_num
      have hinv : (6000 : ℝ)⁻¹ ≥ 1 / 100000 := by
        rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 100000) hpos]
        norm_num
      nlinarith
    linarith
  have hmono : N ^ (-((j : ℝ) / 6000)) ≤ N ^ (-roughD0 * j) :=
    Real.rpow_le_rpow_of_exponent_le hN hcmp
  rw [hδ]
  exact (le_of_eq (hpow.trans (congrArg (fun e => N ^ e) hexp))).trans hmono

end Section2
end CoulombR3

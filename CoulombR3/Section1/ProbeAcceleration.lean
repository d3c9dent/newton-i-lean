import CoulombR3.Section1.Weights

/-!
# A pointwise acceleration bound for test groups

The a priori bound `(N r_ij)⁻¹ ≤ C` from Lemma 1.2 implies a pointwise bound on the corrected
acceleration `u_i'` of order `N`.  This is used when passing from one time-grid point to the
next in the transfer step of Proposition `p:test`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1
namespace TestGroup

variable {k : ℕ} (TG : TestGroup k)

/-- Pointwise bound `‖u_i'(t)‖ ≤ C N + Emax` for a test group with at most `k_star` particles. -/
lemma norm_uDeriv_le {k_star : ℕ} (hk : k ≤ k_star) (i : Fin k) {t : ℝ} (ht : t ∈ TG.J) :
    ‖TG.uDeriv i t‖ ≤
      (k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax := by
  classical
  let C : ℝ := gmConst k_star TG.G TG.C₀ TG.Emax
  have hsepBound : ∀ i j, TG.sim i j → ∀ t ∈ TG.J, (TG.N * TG.r i j t)⁻¹ ≤ C := by
    simpa [C] using (TG.apriori_bounds hk).2.2.1
  have hterm : ∀ j ∈ TG.partners i,
      ‖coulombK (TG.x i t - TG.x j t)‖ ≤ C ^ 2 * TG.N ^ 2 := by
    intro j hj
    have hsim := (TG.mem_partners).mp hj
    have hrpos : 0 < TG.r i j t := TG.hsep i j hsim.1 hsim.2 t ht
    have hinv : (TG.N * TG.r i j t)⁻¹ ≤ C := hsepBound i j hsim t ht
    have hnn : 0 ≤ (TG.N * TG.r i j t)⁻¹ := inv_nonneg.mpr (mul_pos TG.hN hrpos).le
    have hsq : ((TG.N * TG.r i j t)⁻¹) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ hnn hinv 2
    have hnorm : ‖coulombK (TG.x i t - TG.x j t)‖ = (TG.r i j t ^ 2)⁻¹ := by
      simpa [GroupSystem.r] using norm_coulombK (TG.x i t - TG.x j t)
    rw [hnorm]
    have heq : (TG.r i j t ^ 2)⁻¹ = TG.N ^ 2 * ((TG.N * TG.r i j t)⁻¹) ^ 2 := by
      field_simp [ne_of_gt TG.hN, ne_of_gt hrpos]
    rw [heq]
    calc TG.N ^ 2 * ((TG.N * TG.r i j t)⁻¹) ^ 2 ≤ TG.N ^ 2 * C ^ 2 := by gcongr
      _ = C ^ 2 * TG.N ^ 2 := by ring
  have hcard : ((TG.partners i).card : ℝ) ≤ (k_star : ℝ) := by
    have h1 : (TG.partners i).card ≤ k := by
      calc (TG.partners i).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k := by simp
    exact_mod_cast h1.trans hk
  have hsum_norm :
      ‖∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t)‖ ≤
        (k_star : ℝ) * (C ^ 2 * TG.N ^ 2) := by
    calc ‖∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t)‖
        ≤ ∑ j ∈ TG.partners i, ‖coulombK (TG.x i t - TG.x j t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ TG.partners i, C ^ 2 * TG.N ^ 2 := Finset.sum_le_sum hterm
      _ = ((TG.partners i).card : ℝ) * (C ^ 2 * TG.N ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (k_star : ℝ) * (C ^ 2 * TG.N ^ 2) := by
          gcongr
  unfold GroupSystem.uDeriv
  rw [TG.hB_zero i t, add_zero]
  calc ‖TG.N⁻¹ • (∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t)) + TG.F i t‖
      ≤ ‖TG.N⁻¹ • (∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t))‖ +
          ‖TG.F i t‖ := norm_add_le _ _
    _ = TG.N⁻¹ * ‖∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t)‖ +
          ‖TG.F i t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr TG.hN)]
    _ ≤ TG.N⁻¹ * ((k_star : ℝ) * (C ^ 2 * TG.N ^ 2)) + TG.Emax := by
        have h1 : TG.N⁻¹ * ‖∑ j ∈ TG.partners i, coulombK (TG.x i t - TG.x j t)‖ ≤
            TG.N⁻¹ * ((k_star : ℝ) * (C ^ 2 * TG.N ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr TG.hN.le)
        have h2 := TG.hF_bound i t ht
        linarith
    _ = (k_star : ℝ) * C ^ 2 * TG.N + TG.Emax := by
        field_simp [ne_of_gt TG.hN]

lemma norm_uDeriv_castSucc_le {k_star : ℕ} (hk : k ≤ k_star) (i : Fin k) {t : ℝ}
    (ht : t ∈ TG.J) :
    ‖TG.uDeriv i t‖ ≤
      (k_star : ℝ) * (gmConst k_star TG.G TG.C₀ TG.Emax) ^ 2 * TG.N + TG.Emax :=
  TG.norm_uDeriv_le hk i ht

end TestGroup
end Section1
end CoulombR3

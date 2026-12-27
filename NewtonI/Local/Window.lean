import NewtonI.Local.FuseScale

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Local
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Weights
open scoped Classical

namespace Edges
variable {ι : Type*} (G : Edges ι) (P : LocalTestParams) {e f : ι}

lemma chi_rel (P : LocalTestParams) : P.nu = 1000*P.chi := by
  unfold LocalTestParams.chi; ring

lemma threshold_large (e : ι) : G.N^(2*P.lam) ≤ G.testLevel P e := by
  have hν := nu_gap P
  have h : 2*P.lam ≤ 1-4*P.chi + (-(1/3:ℝ))*↑(2:ℕ) := by
    push_cast; linarith [chi_rel P,P.chi_pos]
  apply le_trans (Real.rpow_le_rpow_of_exponent_le G.N_one.le h)
  rw [Real.rpow_add G.nn,Real.rpow_mul_natCast G.nn.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg G.nn.le _) (G.Q_lower e) 2)
    (Real.rpow_nonneg G.nn.le _)

lemma fast_width (hq : G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e) (hd : G.N^(-3*P.chi) ≤ G.θ e) :
    G.h e ≤ G.N^(-3*P.nu+3*P.chi) := by
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg G.nn.le _) hq 3) G.nn.le)
    hd (Real.rpow_nonneg G.nn.le _) (mul_pos G.nn (pow_pos (G.QQ e) _)).le
  rw [G.width]
  refine (inv_anti₀ (mul_pos (mul_pos G.nn (pow_pos (Real.rpow_pos_of_pos G.nn _) _))
    (Real.rpow_pos_of_pos G.nn _)) h).trans_eq ?_
  rw [← Real.rpow_mul_natCast G.nn.le,mul_comm G.N,← Real.rpow_add_one G.nn.ne',
    ← Real.rpow_add G.nn,← Real.rpow_neg G.nn.le]
  congr 1; push_cast; ring

variable {K : ℝ} (S : G.Sizes P K)
include S

lemma threshold_depth (t : G.Tests P) (hw : G.testLevel P e ≤ G.w e) :
    G.isolated P e ∧ G.N^(-3*P.chi) ≤ G.θ e := by
  have hi := (G.classification P S.count t).1 e ((G.threshold_large P e).trans hw)
  refine ⟨hi,?_⟩
  have h := (hw.trans (S.profiles _ hi).cap).trans
    (mul_le_mul_of_nonneg_right S.small
      (show 0 ≤ G.A e by rw [G.height]; exact mul_nonneg (mul_nonneg G.nn.le (sq_nonneg _)) (sq_nonneg _)))
  rw [G.height] at h
  apply le_of_sq_le_sq _ (G.θ_pos e).le
  apply (mul_le_mul_iff_right₀
    (mul_pos (Real.rpow_pos_of_pos G.nn P.chi) (mul_pos G.nn (pow_pos (G.QQ e) 2)))).mp
  rw [mul_assoc _ (G.N*G.Q e^2) (G.θ e^2)]
  apply le_trans _ h
  have he : G.N^P.chi * G.N * (G.N^(-3*P.chi))^2 ≤ G.N^(1-4*P.chi) := by
    rw [← Real.rpow_mul_natCast G.nn.le,← Real.rpow_add_one G.nn.ne',← Real.rpow_add G.nn]
    apply Real.rpow_le_rpow_of_exponent_le G.N_one.le
    push_cast; linarith [P.chi_pos]
  unfold testLevel
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (G.Q e))]

lemma reach (hh : G.h e ≤ G.N^(-3*P.nu+3*P.chi)) :
    G.N^(5*P.chi) ≤ (G.H P/10)/G.h e ∧ G.p e * G.Q e ≤ G.N^(-10*P.chi) := by
  constructor
  · rw [le_div_iff₀ (G.hh e),le_div_iff₀ (by norm_num : (0:ℝ) < 10)]
    have hv : 10 ≤ G.N^P.chi := by linarith [S.margin]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg G.nn.le (5*P.chi)))
      hv (by norm_num) (mul_nonneg (Real.rpow_nonneg G.nn.le _) (Real.rpow_nonneg G.nn.le _))).trans
    rw [← Real.rpow_add G.nn,← Real.rpow_add G.nn,H]
    apply Real.rpow_le_rpow_of_exponent_le G.N_one.le
    linarith [chi_rel P,P.chi_pos]
  · have hq : G.Q e ≤ 1 := (G.path e).scale_upper _ (G.path e).zero
    have h : G.p e*G.Q e ≤ G.h e := (mul_le_of_le_one_right (G.pp e).le hq).trans
      (le_div_self (G.pp e).le (G.QQ e) hq)
    apply (h.trans hh).trans
    exact Real.rpow_le_rpow_of_exponent_le G.N_one.le (by linarith [chi_rel P,P.chi_pos])

end Edges

end
end NewtonI.Local

import NewtonI.Local.Window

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

variable {K : ℝ} (S : G.Sizes P K)

lemma level_pos (e : ι) : 0 < G.testLevel P e :=
  mul_pos (Real.rpow_pos_of_pos G.nn _) (pow_pos (G.QQ e) 2)

lemma central_threshold (e : ι) : G.N^P.chi * G.testLevel P e = G.N^(1-3*P.chi) * G.Q e^2 := by
  rw [testLevel,← mul_assoc,← Real.rpow_add G.nn]
  congr 2
  ring

include S

theorem tail_strict (he : G.isolated P e) (hq : G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e)
    (hd : G.N^(-3*P.chi) ≤ G.θ e) :
    G.outer e (G.H P/10) < G.testLevel P e := by
  let M := (G.H P/10)/G.h e
  have hr := G.reach P S (G.fast_width P hq hd)
  have hM : 1 ≤ M := (Real.one_le_rpow G.N_one.le
    (show 0 ≤ 5*P.chi by linarith [P.chi_pos])).trans hr.1
  have h := (S.profiles e he).tail M hM
  rw [show M*G.h e = G.H P/10 from div_mul_cancel₀ _ (G.hh e).ne'] at h
  have hu : (M^2)⁻¹ ≤ G.N^(-10*P.chi) := by
    apply (inv_anti₀ (pow_pos (Real.rpow_pos_of_pos G.nn _) 2)
      (pow_le_pow_left₀ (Real.rpow_nonneg G.nn.le _) hr.1 2)).trans_eq
    rw [← Real.rpow_mul_natCast G.nn.le,← Real.rpow_neg G.nn.le]
    congr 1; push_cast; ring
  have h1 : (M^2)⁻¹ + G.p e * G.Q e ≤ 2*G.N^(-10*P.chi) := by linarith [hr.2]
  have h2 := mul_le_mul S.small h1
    (add_nonneg (inv_nonneg.mpr (sq_nonneg M)) (mul_pos (G.pp e) (G.QQ e)).le)
    (Real.rpow_nonneg G.nn.le _)
  have h3 := (h.trans (mul_le_mul h2 (G.theta_upper P S he) (G.ww e).le
    (mul_nonneg (Real.rpow_nonneg G.nn.le _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg G.nn.le _)))))
  apply h3.trans_lt
  have heq : G.N^P.chi * (2*G.N^(-10*P.chi)) * (G.N^(1+3*P.chi)*G.Q e^2) =
      2*(G.N^(1-6*P.chi)*G.Q e^2) := by
    rw [mul_left_comm _ 2,mul_assoc 2,← mul_assoc _ _ (G.Q e^2),
      ← Real.rpow_add G.nn,← Real.rpow_add G.nn]
    ring_nf
  rw [heq]
  have hp := mul_pos (Real.rpow_pos_of_pos G.nn (1-6*P.chi)) (pow_pos (G.QQ e) 2)
  apply (mul_lt_mul_of_pos_right (show 2 < G.N^P.chi by linarith [S.margin]) hp).trans_le
  rw [← mul_assoc,← Real.rpow_add G.nn]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le G.N_one.le (by linarith [P.chi_pos])) (sq_nonneg _)

theorem occurrence (t : G.Tests P) {J : Set ℝ}
    (hq : G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e) (hw : G.testLevel P e ≤ (G.μ e).real J) :
    G.isolated P e ∧ G.h e ≤ G.N^(-3*P.nu+3*P.chi) ∧
      ∃ x ∈ J, |x-G.τ e| ≤ G.H P/10 := by
  let := (G.extra e).ω.finite
  have h := hw.trans (measureReal_mono (subset_univ J))
  obtain ⟨hi,hd⟩ := G.threshold_depth P S t h
  refine ⟨hi,G.fast_width P hq hd,?_⟩
  by_contra! hx
  exact (G.tail_strict P S hi hq hd).not_ge (hw.trans (measureReal_mono
    (show J ⊆ {x | G.H P/10 < |x-G.τ e|} from fun x hy => hx x hy)))

lemma margin (he : G.angle P e) : 2*G.testLevel P e ≤ G.w e :=
  (mul_le_mul_of_nonneg_right (by linarith [S.margin] : 2 ≤ G.N^P.chi)
    (G.level_pos P e).le).trans ((G.central_threshold P e).le.trans (G.angle_lower P S he))

end Edges

end
end NewtonI.Local

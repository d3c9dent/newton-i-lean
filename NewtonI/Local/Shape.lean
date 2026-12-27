import NewtonI.Local.Central
import NewtonI.Weights.Density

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

/-! Turn analytic bounds into the common inputs of the local tests. -/
lemma amp_eq (e : ι) : G.A e = (G.path e).amp (G.τ e) := by
  rw [A,Pulse.amp,Pulse.m,Pulse.N,G.same]
  unfold N p Q
  simp only [mul_inv,div_eq_mul_inv,mul_assoc]

lemma θ_eq (e : ι) : G.θ e = (G.path e).depth (G.τ e) := by
  rw [θ,Pulse.depth,Pulse.m,Pulse.N,G.same]
  unfold N p Q
  simp only [mul_inv,div_eq_mul_inv,mul_assoc]

def common (C : ℝ) := 288*C^13

lemma common_le {C a : ℝ} (hc : 1 ≤ C) {j : ℕ} (hj : j ≤ 13) (ha : a ≤ 288) :
    a*C^j ≤ common C := mul_le_mul ha (pow_le_pow_right₀ hc hj)
      (pow_nonneg (zero_le_one.trans hc) _) (by norm_num)

lemma common_large {C : ℝ} (hc : 1 ≤ C) : C ≤ common C := by
  simpa only [one_mul,pow_one] using common_le hc (show 1 ≤ 13 by decide)
    (show (1:ℝ) ≤ 288 by norm_num)

lemma shape_of_uniform {C : ℝ} (u : Weights.Uniform (G.extra e) (G.τ e) C) :
    G.Shape e (common C) := by
  constructor
  · rw [G.amp_eq]
    exact u.base_weight.trans (mul_le_mul_of_nonneg_right
      (common_le u.one (by decide) (by norm_num)) (G.ww e).le)
  · rw [G.amp_eq]
    exact u.weight_cap.trans (mul_le_mul_of_nonneg_right
      (common_le u.one (by decide) (by norm_num)) u.AA.le)
  · rw [G.θ_eq]; exact u.depth.trans (common_large u.one)
  · rw [G.amp_eq]
    apply u.D_upper.trans
    have hh : 9*C ≤ common C := by
      simpa using common_le u.one (show 1 ≤ 13 by decide) (show (9:ℝ) ≤ 288 by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (G.QQ e).le) u.AA.le
  · exact fun _ hm => u.tail hm

theorem sizes_of_uniform {C : ℝ} (hc : 2 ≤ C) (hk : common C ≤ G.N^P.chi)
    (hn : Count P G.N ∧ Real.log G.N ≤ G.N^P.nu ∧ 4 ≤ G.N^P.nu ∧ 200 ≤ G.N^P.chi)
    (h₀ : ∀ e, G.Q e < 1 → (G.path e).r 0 ≤ G.Q e)
    (hu : ∀ e, G.isolated P e → Weights.Uniform (G.extra e) (G.τ e) C) :
    G.Sizes P (common C) :=
  ⟨le_trans (by linarith : 1 ≤ C) (common_large (by linarith)),hk,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,h₀,
    fun _ hi => G.shape_of_uniform (hu _ hi)⟩

theorem eventually_power {c a b : ℝ} (hc : 0 ≤ c) (h : a < b) :
    ∀ᶠ n : ℝ in atTop, c*n^a ≤ n^b := by
  obtain ⟨n,_,hn⟩ := eventually_const_mul_rpow_le h hc
  exact (eventually_ge_atTop n).mono hn

theorem size_exponent {r χ : ℝ} (h : 13*r < χ) :
    ∀ᶠ n : ℝ in atTop, common (n^r) ≤ n^χ := by
  filter_upwards [eventually_power (show (0:ℝ) ≤ 288 by norm_num) h,
    eventually_gt_atTop 0] with n hn hp
  unfold common
  rw [← Real.rpow_mul_natCast hp.le,show r*↑(13:ℕ) = 13*r by push_cast; ring]
  exact hn

end Edges

end
end NewtonI.Local

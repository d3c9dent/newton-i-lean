import NewtonI.Net.Budget

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

def Eligible {A : Cover.Family} {k : ℕ} (u b : ℝ) (D : Selection A k) :=
  D.R.Stopped ∧ D.R.traceSize ∧ u ∈ D.P.J ∧ ∀ i, ∀ t ∈ Icc 0 u, ‖D.g i t‖ ≤ b

variable {B k K : ℕ} {L M E C u b d : ℝ}
theorem Uniform.fine (h : Uniform B L M E C) (hk : k ≤ B) (A : Cover.Family)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hn : 3 ≤ (A.n:ℝ)) (ha : 8*(factor B)^2 ≤ A.b)
    (hu : u ∈ A.I) (hb : (A.n:ℝ)⁻¹ ≤ b) (hd : (A.n:ℝ)⁻¹ ≤ d) (hd' : d ≤ 1)
    (P : Selection A k → Prop) (hp : ∀ D, P D → D.R.q.K = K ∧ Eligible u b D) :
    Covered P (Real.exp ((C*price B K)*(A.b^30*Real.log A.n+d⁻¹))) (Close u (C*d*b) (C*b)) := by
  have hh : 8*(factor k)^2 ≤ A.b :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold factor; positivity) (factor_mono hk) 2) (by norm_num)) ha
  let J := k*k*Trial.levelCost k K A.b
  have hg : ∀ D, P D → Admissible D u b J := by
    intro D hD
    obtain ⟨he,hs,ht,hu',hg⟩ := hp D hD
    refine ⟨hu',hg,fun h₀ => ?_⟩
    rw [show J = k*k*Trial.levelCost k D.R.q.K A.b by rw [he]]
    exact D.fine hs ht hu' h₀ hh
  apply (h.net hk A hL hM hE hn u b d hu hb hd hd' J P hg).enlarge
  have hl := zero_le_one.trans (one_le_log_of_three_le hn)
  have hdp : 0 < d := (inv_pos.mpr (by linarith : 0 < (A.n:ℝ))).trans_le hd
  rw [Real.exp_le_exp,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.large)
  rw [entropy,mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (fine_bound hk K A.b1) hl)
    (le_mul_of_one_le_left (inv_pos.mpr hdp).le (pay B K))

/-- Passage-only version, uniform in the fine exponents and independent of K₀. -/
theorem Uniform.coarse (h : Uniform B L M E C) (hk : k ≤ B) (A : Cover.Family)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hn : 3 ≤ (A.n:ℝ)) (hu : u ∈ A.I) (hb : (A.n:ℝ)⁻¹ ≤ b)
    (P : Selection A k → Prop) (hp : ∀ D, P D → D.ordinary ∧ Eligible u b D) :
    Covered P ((A.n:ℝ)^(C*(price B 0+1))) (Close u (C*b) (C*b)) := by
  let J := k*k*Trial.passageCost k
  have hg : ∀ D, P D → Admissible D u b J := by
    intro D hD
    obtain ⟨ho,hs,ht,hu',hg⟩ := hp D hD
    exact ⟨hu',hg,fun h₀ => D.coarse hs ht hu' h₀ ho⟩
  have hh := h.net hk A hL hM hE hn u b 1 hu hb
    (inv_le_one_of_one_le₀ (by linarith)) le_rfl J P hg
  rw [mul_one] at hh
  apply hh.enlarge
  have hl := one_le_log_of_three_le hn
  rw [Real.rpow_def_of_pos (by linarith : 0 < (A.n:ℝ)),Real.exp_le_exp,
    mul_comm (Real.log _),mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.large)
  have he : ↑J+(2:ℝ) ≤ price B 0+1 := coarse_bound hk
  unfold entropy
  rw [inv_one]
  linarith only [hl,mul_le_mul_of_nonneg_right he (zero_le_one.trans hl)]

end
end NewtonI.Net

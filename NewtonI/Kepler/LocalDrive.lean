import NewtonI.Kepler.Duration

/-! On a short arc the eccentricity and the tidal terms are bounded
in units of (a(s)+ℓ)² ‖e(s)‖/a(s). -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler
noncomputable section
set_option maxHeartbeats 1000000
namespace Arc
variable (P : Arc)
def tideCost (K : ℝ) := 960*(16*K^2)^7*boost K
lemma tide_eq : tideCost P.K = 960*P.C^7*boost P.K := rfl
lemma tide_ge : 4*P.C ≤ tideCost P.K := by
  rw [P.tide_eq]
  linarith only [le_mul_of_one_le_right (pow_nonneg P.Cpos.le 7) P.boost_one,
    le_self_pow₀ (n:=7) P.C1 (by decide),P.Cpos]
lemma tide_one : 1 ≤ tideCost P.K := by linarith [P.tide_ge,P.C1]
lemma tide_pos : 0 < tideCost P.K := zero_lt_one.trans_le P.tide_one
end Arc
namespace Variation
open Arc
variable {P : Arc} (V : Variation P) {t u : ℝ}

def input := ‖V.e V.s‖ / P.a V.s
def budget (t : ℝ) := tideCost P.K * P.width V.s t^2 * V.input
lemma input_nn : 0 ≤ V.input := div_nonneg (norm_nonneg _) (P.apos V.start).le
lemma input_eq : P.a V.s*V.input = ‖V.e V.s‖ :=
  mul_div_cancel₀ _ (P.apos V.start).ne'
lemma budget_nn (t : ℝ) : 0 ≤ V.budget t :=
  mul_nonneg (mul_nonneg P.tide_pos.le (sq_nonneg _)) V.input_nn
lemma budget_large (t : ℝ) : 4*P.C*P.r V.s*V.input ≤ V.budget t := by
  unfold budget
  rw [← P.a2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul P.tide_ge
    (pow_le_pow_left₀ (P.apos V.start).le (P.width_ge _ _) _) (sq_nonneg _) P.tide_pos.le)
    V.input_nn
lemma start_budget (t : ℝ) : P.r V.s*‖V.e V.s‖ ≤ P.a V.s*V.budget t := by
  rw [← V.input_eq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (P.apos V.start).le
  exact (le_mul_of_one_le_left (mul_nonneg (P.rpos V.start).le V.input_nn)
    (show 1 ≤ 4*P.C by linarith [P.C1])).trans
    (by rw [← mul_assoc]; exact V.budget_large t)

variable (h : V.d V.s = 0)
include h
lemma local_size (hu : u ∈ P.I) :
    V.size u ≤ 24*P.C^2*boost P.K*V.input := by
  apply (mul_le_mul_iff_right₀ (P.apos V.start)).mp
  have h₁ := mul_le_mul_of_nonneg_left (V.size_control hu) (P.apos V.start).le
  have h₂ := mul_le_mul_of_nonneg_left (V.impulse_size h) P.boost_pos.le
  rw [← V.input_eq] at h₂
  linarith only [h₁,h₂]

lemma local_tide (ht : t ∈ P.I) (hu : u ∈ uIcc V.s t) :
    40*P.C^3*P.r u*V.size u ≤ V.budget t := by
  have hc := P.Cpos
  have h₁ := mul_le_mul (P.width_rad V.start ht hu) (V.local_size h
    (uIcc_subset_Icc V.start ht hu)) (V.size_nn _) (by positivity)
  rw [budget,P.tide_eq]
  linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hc.le 3)]

lemma local_dot (ht : t ∈ P.I) (hu : u ∈ uIcc V.s t) :
    ‖V.Ddot u‖ ≤ V.budget t := by
  have hu' := uIcc_subset_Icc V.start ht hu
  apply (le_mul_of_one_le_left (norm_nonneg _) P.q2).trans
  apply (V.Ddot_bound hu').trans
  exact (mul_le_mul_of_nonneg_left (V.smallY _) (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg P.Cpos.le 3)) (P.rpos hu').le)).trans
    (V.local_tide h ht hu)

lemma local_D (ht : t ∈ P.I) (hb : P.Brief V.s t) (hu : u ∈ uIcc V.s t) :
    ‖V.D u‖ ≤ 2*V.budget t := by
  have h₁ := P.bound_to V.start ht hu (fun _ => V.dD) (fun _ => V.local_dot h ht)
  have h₂ := V.impulse_D h
  have h₃ := V.budget_large t
  rw [← V.input_eq] at h₂
  rw [← P.a2] at h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (P.brief_l hb) (V.budget_nn t)]

lemma local_extra (ht : t ∈ P.I) (hu : u ∈ uIcc V.s t) :
    ‖V.extraW u‖ ≤ V.budget t ∧ |V.extraB u| ≤ V.budget t := by
  have hu' := uIcc_subset_Icc V.start ht hu
  have h' : P.r u*(10*P.C^3*V.size u) ≤ V.budget t := by
    linarith only [V.local_tide h ht hu,V.budget_nn t]
  exact ⟨(V.extraW_bound hu').trans h',(V.extraB_bound hu').trans h'⟩

end Variation
end
end NewtonI.Kepler

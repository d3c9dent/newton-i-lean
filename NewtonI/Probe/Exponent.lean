import NewtonI.Probe.Scales

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

variable {γ : ℝ}
lemma rate_gain (hn : 0 < (N:ℝ)) (h : Listed N γ R) :
    (N:ℝ)^(2*γ) ≤ N*R^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) h.1 2) hn.le)
  rw [← Real.rpow_mul_natCast hn.le]
  rw [show (N:ℝ)*(N:ℝ)^((-(1/2:ℝ)+γ)*↑(2:ℕ)) =
    (N:ℝ)^(1+((-(1/2:ℝ)+γ)*↑(2:ℕ))) by
      rw [Real.rpow_add hn,Real.rpow_one]]
  exact le_of_eq (congrArg (fun z : ℝ => (N:ℝ)^z) (by push_cast;ring))

lemma extra_cost (A : ℝ) (ha : 0 ≤ A) (hc : 0 < c) (hk : 30*q.κ < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ R, Listed N γ R →
      A*((q.b N)^30*probeLog N) ≤ (c/2)*N*R^2*probeH N/probeLog N := by
  have hγ : 0 < 2*γ-q.κ*↑(30:ℕ) := by norm_num; linarith [q.hk]
  filter_upwards [eventually_ge_atTop 256,log_le 3 (2*A/c) (by positivity) hγ] with N hn hl
  intro R hr
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL := pull_probeLog_ge_one hn
  have hL₀ := zero_lt_one.trans_le hL
  have h₀ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (N:ℝ)^(q.κ*↑(30:ℕ)) by positivity)
  rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_mul_natCast hp.le] at h₀
  have hh := h₀.trans (rate_gain hp hr)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (probe_probeH_ge_inv_log hL) (by positivity : 0 ≤ c/2*N*R^2)) hL₀.le)
  unfold Settings.b
  field_simp at hh ⊢
  linarith only [hh]

def overhead (K : ℕ) (q : Settings) (W : ℝ) := W*price K q.K * (10*W)
def excess (K : ℕ) (q : Settings) (N : ℕ) (W : ℝ) :=
  (W*price K q.K)*((q.b N)^30*probeLog N)

lemma split_base (N K : ℕ) (q : Settings) (W : ℝ) :
    base N K q W = Real.exp (excess K q N W)*Real.exp (overhead K q W*(probeLog N)^2) := by
  rw [base,← Real.exp_add,delta,ratio,Real.rpow_neg (show 0 ≤ probeLog N from by
    by_cases h : N=0
    · simp [h,probeLog]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)),
    Real.rpow_two,mul_inv,inv_inv,inv_inv,overhead,excess]
  congr 1
  ring

lemma slots_bound (h : 1 ≤ (N:ℝ)) : (slots N:ℝ) ≤ 2*(N:ℝ)^20 := by
  have ht := one_le_pow₀ h (n:=20)
  unfold slots
  push_cast
  linarith
lemma pre_factor (h : 1 ≤ (N:ℝ)) (K : ℕ) :
    (N:ℝ)*(K+1:ℝ)*K*(slots N:ℝ)^3 ≤ 8*(K+1:ℝ)*K*(N:ℝ)^61 := by
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (slots_bound h) 3) (by positivity))
  exact le_of_eq (by ring)


end
end NewtonI.Probe

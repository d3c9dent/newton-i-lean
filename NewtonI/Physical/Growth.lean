import NewtonI.Physical.Costs
import CoulombR3.Section1.Probe

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix

def varrho (n : ℕ) (γ t : ℝ) := (n:ℝ)^(-(1/2:ℝ)+γ) * Real.exp (t/probeH n)
def allowance (n : ℕ) (γ C t : ℝ) := C*probeLog n*Real.sqrt (probeH n)*varrho n γ t

variable {n K : ℕ} {T C γ κ η t u : ℝ}

lemma allowance_mono (hn : 3 ≤ (n:ℝ)) (hc : 0 ≤ C) (γ : ℝ) (h : t ≤ u) :
    allowance n γ C t ≤ allowance n γ C u := by
  have hp : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hl := probeLog_pos hp
  unfold allowance varrho
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (probeH_pos hp).le))
    (by positivity)) (by positivity)

lemma growth (T : ℝ) (h : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp (T/probeH n) ≤ (n:ℝ)^η := by
  have ht := ((tendsto_rpow_atTop (show (0:ℝ) < 1/5 by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop (T/η))
  filter_upwards [ht,eventually_gt_atTop 1] with n hn hn'
  have hl := probeLog_pos hn'
  have hp : 0 < (n:ℝ) := by positivity
  change T/η ≤ probeLog n^(1/5:ℝ) at hn
  rw [Real.rpow_def_of_pos hp,Real.exp_le_exp,div_le_iff₀ (probeH_pos hn')]
  apply ((div_le_iff₀ h).mp hn).trans_eq
  change probeLog n^(1/5:ℝ)*η = probeLog n*η*probeLog n^(-(4/5:ℝ))
  rw [mul_right_comm,mul_comm (probeLog n) (probeLog n^(-(4/5:ℝ))),← Real.rpow_add_one hl.ne']
  congr 2
  norm_num

theorem allowance_limit (T : ℝ) (hc : 0 < C) (hγ : γ < η) :
    ∀ᶠ n : ℕ in atTop, 4*allowance n γ C T ≤ (n:ℝ)^(-(1/2:ℝ)+η) := by
  let d := (η-γ)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hγ)
  have h₁ := (eventually_log_lt_power hd (show 0 < 4*C by positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,growth T hd,
    eventually_ge_atTop 3] with n hn hg hs
  have h₃ : 3 ≤ (n:ℝ) := by exact_mod_cast hs
  have hl : 1 ≤ probeLog n := (one_lt_log_of_three_le h₃).le
  have hp : 0 < (n:ℝ) := by linarith
  have ha : Real.sqrt (probeH n) ≤ 1 := Real.sqrt_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num : -(4/5:ℝ) ≤ 0))
  have h₂ : 4*C*probeLog n*Real.sqrt (probeH n) ≤ (n:ℝ)^d :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (zero_le_one.trans hl)) ha).trans hn.le
  unfold allowance varrho
  rw [← mul_assoc 4 _ (_*Real.exp _),← mul_assoc 4 _ (Real.sqrt _),← mul_assoc 4 C _]
  apply (mul_le_mul h₂ (mul_le_mul_of_nonneg_left hg
    (Real.rpow_nonneg hp.le (-(1/2:ℝ)+γ))) (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  unfold d; ring

lemma charge_one (hn : 3 ≤ (n:ℝ)) (κ : ℝ) :
    charge n ((n:ℝ)^κ) 1 = Real.sqrt (Real.log n)*(n:ℝ)^(-(1/2:ℝ)+100*κ) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_pos_of_three_le hn
  rw [charge,mul_one,Real.sqrt_div hl.le,← Real.rpow_mul_natCast hp.le,
    Real.rpow_add hp,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
  rw [show κ * ↑(100:ℕ) = 100*κ by push_cast; ring]
  ring

theorem costs_eventual (P : LocalTestParams) (T : ℝ) (K : ℕ) (hc : 0 < C)
    (hγ : γ < P.rho/12) (hκ : 100*κ < P.rho/12) :
    ∀ᶠ n : ℕ in atTop, Costs P n ((n:ℝ)^κ) (allowance n γ C T) K := by
  have h₁ := eventually_log_lt_power (sub_pos.mpr hκ)
    (show 0 < 4*((K:ℝ)+1) by positivity)
  have h₂ := tendsto_rpow_atTop (show 0 < P.rho/12 by have := P.rho_pos; positivity)
  filter_upwards [eventually_ge_atTop 3,allowance_limit T hc hγ,
    tendsto_natCast_atTop_atTop.eventually h₁,
    tendsto_natCast_atTop_atTop.eventually (h₂.eventually (eventually_ge_atTop 2))] with n hn ha hl hh
  have hp : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hw : 1 < probeLog n := one_lt_log_of_three_le hp
  have hL : 0 < probeLog n := by linarith
  refine ⟨hp,by unfold allowance varrho; positivity,ha,?_,hh⟩
  rw [charge_one hp,← mul_assoc]
  have h₃ : 4*((K:ℝ)+1)*Real.sqrt (Real.log n) ≤ (n:ℝ)^(P.rho/12-100*κ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hL.le,by rw [sq]; exact le_mul_of_one_le_right hL.le hw.le⟩) (by positivity)).trans hl.le
  apply (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hn'.le _)).trans_eq
  rw [← Real.rpow_add hn']
  congr 1
  ring

end
end NewtonI.Physical

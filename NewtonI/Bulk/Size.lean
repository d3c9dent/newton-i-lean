import NewtonI.Bulk.Log

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

open Physical.Trial

lemma gamma_small (q : Settings) : q.γ < 1/20 := by
  have h := q.small
  rw [LocalTestParams.a_eq] at h
  have h' := q.test.hlam_lt
  norm_num at h'
  linarith

lemma upper_step (q : Settings) :
    ∀ᶠ n : ℕ in atTop, top q n * probeLog n * Real.sqrt (probeH n) ≤ probeH n := by
  filter_upwards [grows 2,Probe.log_le 2 1 zero_le_one
    (show 0 < 1/2-2*q.γ by linarith [gamma_small q]),eventually_gt_atTop 0]
    with n hl h hn
  have hp : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ probeLog n := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  have hh : 0 < probeH n := Real.rpow_pos_of_pos h₂ _
  have hg : top q n * (probeLog n)^2 ≤ 1 := by
    rw [top,show -(1/2:ℝ)+2*q.γ = -(1/2-2*q.γ) by ring,Real.rpow_neg hp.le,
      inv_mul_le_iff₀ (by positivity),mul_one]
    rwa [one_mul] at h
  have hy := mul_le_mul_of_nonneg_right (log_root h₁)
    (show 0 ≤ top q n * probeLog n from mul_nonneg (Real.rpow_nonneg hp.le _) h₂.le)
  rw [one_mul] at hy
  apply (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hh.le)
  exact hy.trans (by nlinarith only [mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (probeH n))])

theorem size_eventual (q : Settings) (hL : 0 ≤ L) (G : ℝ) (hk : 202*q.κ < q.β/4) :
    ∀ᶠ n : ℕ in atTop, Size q L G n := by
  have he := (expense_major q.K hL G).2.2.2
  have hg := zero_lt_one.trans_le (gr_one hL)
  have ht : 100*q.κ+q.β/2 < q.γ := by
    unfold Settings.β at *
    linarith [q.hk,q.hg]
  have hK : 0 < (q.K:ℝ) := by
    have := q.K_large
    exact pos_of_mul_pos_right (by linarith : 0 < q.β * q.K) q.bp.le
  filter_upwards [grows 2,size_step q L,count_scales q,upper_step q,
      Net.charge_eventual (2*gron L*q.K) (κ:=q.κ) (by positivity) ht,
      Probe.log_le 1 (4*(gron L*q.K)) (by positivity) (sub_pos.mpr hk),
      Probe.log_le 3 (expense q.K L G) (zero_le_one.trans he) (sub_pos.mpr ht),
      eventually_gt_atTop 0] with n hl hs hc hu hq hi hw hn
  have hp : 0 < (n:ℝ) := by positivity
  have h₁ : 1 ≤ probeLog n := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  refine ⟨hl,hs.1,hs.2.1,hs.2.2,hq,?_,?_,hu,hc⟩
  · rw [pow_one,Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hi
    rw [Settings.b,← Real.rpow_mul_natCast hp.le,
      show q.κ*((202:ℕ):ℝ) = 202*q.κ by push_cast;ring,mul_right_comm]
    exact hi
  · rw [span_base q hp,Settings.b,← Real.rpow_mul_natCast hp.le,
      show q.κ*((100:ℕ):ℝ) = 100*q.κ by push_cast;ring,mul_assoc _ ((n:ℝ)^(_*q.κ)),
      ← Real.rpow_add hp]
    rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hw
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
    have hb : 0 ≤ expense q.K L G := zero_le_one.trans he
    have h := mul_le_mul_of_nonneg_left (log_root h₁)
      (show 0 ≤ expense q.K L G * (probeLog n)^2 * (n:ℝ)^(100*q.κ+q.β/2) by positivity)
    rw [mul_one] at h
    apply h.trans_eq
    ring


end
end NewtonI.Bulk

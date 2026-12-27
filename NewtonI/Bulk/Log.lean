import NewtonI.Bulk.Numbers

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

lemma grows (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ probeLog n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
lemma fifth (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ probeLog n^(1/5:ℝ) :=
  ((tendsto_rpow_atTop (show 0 < (1/5:ℝ) by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop C)

lemma time_step (hl : 0 < probeLog n) :
    probeLog n * Real.sqrt (probeH n) * probeH n = (probeLog n^(1/5:ℝ))⁻¹ := by
  rw [probeH,Real.sqrt_eq_rpow,← Real.rpow_mul hl.le,mul_assoc,← Real.rpow_add hl,
    mul_comm,← Real.rpow_add_one hl.ne',← Real.rpow_neg hl.le]
  congr 1; norm_num

lemma size_step (q : Settings) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    1/probeH n + Real.log 2 ≤ q.γ * probeLog n ∧
    q.C₁*probeLog n * Real.sqrt (probeH n) + 1 ≤ (probeLog n)^2 ∧
    2*gron L*(q.C₁*probeLog n*Real.sqrt (probeH n))*probeH n ≤ 1 := by
  filter_upwards [grows 2,grows (q.C₁+1),fifth (2/q.γ),fifth (2*gron L*q.C₁)]
    with n h₀ h₁ h₂ h₃
  have hl : 1 ≤ probeLog n := by linarith
  have hp := zero_lt_one.trans_le hl
  have h := h_le hl
  refine ⟨?_,?_,?_⟩
  · have hh : 1/probeH n = probeLog n^(4/5:ℝ) := by
      rw [probeH,one_div,Real.rpow_neg hp.le,inv_inv]
    have he : Real.log 2 ≤ probeLog n^(4/5:ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      exact le_trans (by linarith : Real.log 2 ≤ 1) (Real.one_le_rpow hl (by norm_num))
    rw [hh]
    apply le_trans (add_le_add le_rfl he)
    rw [← two_mul]
    apply le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ q.hg).mp h₂) (by positivity))
    rw [mul_comm _ q.γ,mul_assoc,← Real.rpow_add hp]
    norm_num
  · have hc := q.cost
    apply le_trans (add_le_add (mul_le_of_le_one_right
      (show 0 ≤ q.C₁*probeLog n by positivity) (Real.sqrt_le_one.mpr h)) hl)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hp.le]
  · rw [show 2*gron L*(q.C₁*probeLog n*Real.sqrt (probeH n))*probeH n =
        2*gron L*q.C₁*(probeLog n*Real.sqrt (probeH n)*probeH n) by ring,
        time_step hp,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact h₃

lemma count_scales (q : Settings) :
    ∀ᶠ n : ℕ in atTop, dyadicScaleCount n q.γ ≤ n := by
  have hh := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hg := q.hg
  filter_upwards [grows 2,Probe.log_le 1 (q.γ/Real.log 2+1) (by positivity) zero_lt_one]
    with n hl h
  have hp : 0 ≤ probeLog n := by linarith
  rw [pow_one,Real.rpow_one] at h
  unfold dyadicScaleCount
  have hh' := Nat.floor_le (show 0 ≤ q.γ * probeLog n / Real.log 2 by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  change (⌊q.γ * probeLog n / Real.log 2⌋₊:ℝ)+1 ≤ (n:ℝ)
  simp only [div_eq_mul_inv] at h hh' ⊢
  linarith


end
end NewtonI.Bulk

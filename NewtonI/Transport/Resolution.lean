import NewtonI.Transport.Discrepancy

/-! Select one deterministic resolution and control its exceptional event. -/
open Set Function MeasureTheory ProbabilityTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Concentration Particles
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 700000

variable {n : ℕ} (hn : 0 < n)
def width (n : ℕ) := (n:ℝ)^(-(1/6:ℝ))
lemma width_sq (n : ℕ) : width n^2 = (n:ℝ)^(-(1/3:ℝ)) := by
  rw [width,← Real.rpow_mul_natCast (by positivity)]
  norm_num
include hn
lemma width_pos : 0 < width n := by unfold width; positivity
lemma width_le : width n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
lemma width_six : width n ^ 6 * n = 1 := by
  rw [width,← Real.rpow_mul_natCast (by positivity)]
  norm_num
  rw [Real.rpow_neg_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'
lemma root : Real.sqrt n * width n^3 = 1 := by
  have := width_pos hn
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm (n:ℝ),show 3*2=6 by rfl,
      width_six hn,one_pow]

lemma resolution : ∃ J : ℕ, (2:ℝ)^J ≤ (width n)⁻¹ ∧ (width n)⁻¹ < 2^(J+1) :=
  exists_nat_pow_near ((one_le_inv₀ (width_pos hn)).mpr (width_le hn)) (by norm_num)

def depth := (resolution hn).choose

lemma depth_bound : w (depth hn) ≤ 4 * width n^2 := by
  have h := (resolution hn).choose_spec.2
  change (width n)⁻¹ < 2^(depth hn+1) at h
  have hp := width_pos hn
  rw [pow_succ,inv_lt_iff_one_lt_mul₀ hp] at h
  have hh := pow_le_pow_left₀ zero_le_one h.le 2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^depth hn)^2)
  rw [w_scale]; linarith only [hh]

variable (μ : Measure PhasePoint) [IsProbabilityMeasure μ] (R : ℝ)

lemma mean_bound :
    (∫ x, Z μ R (depth hn) x ∂product μ n) ≤ 8*width n^2 := by
  apply (Z_mean μ R _ hn).trans
  have hp := width_pos hn
  have hr : 0 < Real.sqrt n := by positivity
  have h : (2:ℝ)^depth hn ≤ (width n)⁻¹ := (resolution hn).choose_spec.1
  rw [div_le_iff₀ hr]
  apply le_of_mul_le_mul_right _ hp
  have h₁ := mul_le_mul_of_nonneg_right h hp.le
  rw [inv_mul_cancel₀ hp.ne'] at h₁
  linarith only [h₁,root hn]

def meshGood : Set (State n) := {x | Z μ R (depth hn) x ≤ 9*width n^2}

omit [IsProbabilityMeasure μ] in
lemma mesh_meas : MeasurableSet (meshGood hn μ R) :=
  measurableSet_le (Z_meas _ _ _ _) measurable_const

omit [IsProbabilityMeasure μ] in
lemma mesh_symm : SymmetricEvent (meshGood hn μ R) :=
  fun σ x => by
    change Z μ R (depth hn) (x ∘ σ) ≤ _ ↔ Z μ R (depth hn) x ≤ _
    rw [Z_symm]

theorem mesh_probability :
    (product μ n).real (meshGood hn μ R)ᶜ ≤ 16 * width n^2 := by
  have hp := width_pos hn
  have hc := tail (Z_L2 μ R (depth hn) hn) (pow_pos hp 2)
  apply (measureReal_mono (s₂:={x | width n^2 ≤
      |Z μ R (depth hn) x - ∫ y, Z μ R (depth hn) y ∂product μ n|}) ?_).trans
  · apply hc.trans
    apply (div_le_div_of_nonneg_right (Z_variance μ R (depth hn) hn) (sq_nonneg _)).trans_eq
    field_simp
    linarith only [width_six hn]
  intro x hx
  have hh : ¬ Z μ R (depth hn) x ≤ 9*width n^2 := hx
  simp only [mem_ofPred_eq]
  apply le_trans _ (le_abs_self _)
  linarith only [hh,mean_bound hn μ R]

end
end NewtonI.Transport

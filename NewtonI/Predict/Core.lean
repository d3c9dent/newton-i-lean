import NewtonI.Binary.Flow

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}


/-- Attractive force with a harmonic continuation on the ball of radius R.
It is finite even if the Kepler continuation passes through the origin. -/
def core (R : ℝ) (x : R3) := -((max R ‖x‖ ^ 3)⁻¹ • x)

lemma exterior (h : R ≤ ‖x‖) : core R x = gravity x := by
  rw [core,max_eq_right h]; rfl

lemma interior (h : ‖x‖ ≤ R) : core R x = -((R^3)⁻¹ • x) := by
  rw [core,max_eq_left h]

lemma core_eq (h : 0 < R) (x : R3) : core R x = Binary.cut R x := by
  rcases le_total R ‖x‖ with e|e
  · rw [exterior e,Binary.cut_exact h e]
  have v : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),inv_mul_eq_div]
    exact div_le_one_of_le₀ e h.le
  rw [interior e,Binary.cut,VP.outer,VP.coeff,max_eq_left v,one_pow,inv_one,one_smul,smul_neg,
    smul_smul,←mul_inv,←pow_succ]

lemma core_change {l z h : ℝ} (hp : 0 < ρ) (hl : ρ ≤ l) (hw : l ≤ h)
    (hz : 0 ≤ z) (hu : z ≤ l) :
    |(l^3)⁻¹-(h^3)⁻¹| * z ≤ 3/ρ^3 * (h-l) := by
  have h₁ := hp.trans_le hl
  have h₂ := h₁.trans_le hw
  rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) (pow_le_pow_left₀ h₁.le hw 3)))]
  calc
    _ = (z*(h^2+h*l+l^2)) / (h^3*l^3) * (h-l) := by field_simp; ring
    _ ≤ 3/l^3 * (h-l) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hw)
      have hh : h^2+h*l+l^2 ≤ 3*h^2 := by nlinarith
      have hm := mul_le_mul (hu.trans hw) hh (by positivity) h₂.le
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hp.le hl 3))
      (sub_nonneg.mpr hw)

lemma change_small (hp : 0 < ρ) (hr : ρ ≤ R) (hs : R ≤ S) (x : R3) :
    ‖core R x-core S x‖ ≤ 3/ρ^3 * |R-S| := by
  rw [core,core,neg_sub_neg,norm_sub_rev,← sub_smul,norm_smul,Real.norm_eq_abs]
  have h : max S ‖x‖ - max R ‖x‖ ≤ |R-S| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs),sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left R ‖x‖]) (by linarith [le_max_right R ‖x‖])
  exact (core_change hp (hr.trans (le_max_left ..)) (max_le_max_right _ hs)
    (norm_nonneg _) (le_max_right _ ‖x‖)).trans (mul_le_mul_of_nonneg_left h (by positivity))

lemma change_radius (hp : 0 < ρ) (hr : ρ ≤ R) (hs : ρ ≤ S) (x : R3) :
    ‖core R x-core S x‖ ≤ 3/ρ^3 * |R-S| := by
  rcases le_total R S with h|h
  · exact change_small hp hr h x
  rw [norm_sub_rev,abs_sub_comm]
  exact change_small hp hs h x

end
end NewtonI.Predict


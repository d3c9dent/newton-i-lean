import NewtonI.TV.Gaussian

/-! Newton-I, §9.3. A uniform positive probability density dominates
f_t at the reference endpoint up to an exponential in the squared
*labelled* error. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

lemma exp_ratio {u v : ℝ} (hv : 0 ≤ v) :
    1 + u * Real.exp v ≤ Real.exp (u + v) := by
  rw [Real.exp_add]
  calc
    _ ≤ (u+1) * Real.exp v := by
      linarith [Real.one_le_exp_iff.mpr hv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos v).le

namespace VP.ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T)
def ratioConst : ℝ := P.cf * Gaussian.factor P.c₀ + 2
lemma ratioConst_pos : 0 < P.ratioConst :=
  add_pos (mul_pos P.hcf (Gaussian.factor_pos _)) (by norm_num)

lemma ratio_aux {w z : PhasePoint} (hw : ‖w‖ ≤ P.c₀)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    1 + P.cf * ‖w-z‖^2 / (η * Gaussian.G.f z) ≤
      Real.exp (P.ratioConst * ‖w-z‖^2 / η) := by
  have hc := P.hcf
  have hf := Gaussian.factor_pos P.c₀
  let q := ‖w-z‖^2
  have hq : 0 ≤ q := sq_nonneg _
  calc
    _ = 1 + (P.cf * q / η) * (Gaussian.G.f z)⁻¹ := by unfold q; ring
    _ ≤ 1 + (P.cf * q / η) * (Gaussian.factor P.c₀ * Real.exp (2*q)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Gaussian.reciprocal_bound hw z)
        (by positivity))
    _ ≤ Real.exp (P.cf * q / η * Gaussian.factor P.c₀ + 2*q) := by
      rw [← mul_assoc]
      exact exp_ratio (by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change P.cf * q / η * Gaussian.factor P.c₀ + 2*q ≤
        (P.cf*Gaussian.factor P.c₀+2) * q / η
      field_simp
      nlinarith [mul_le_of_le_one_right hq hη']

theorem gaussian_majorant {t : ℝ} (ht : t ∈ Icc 0 T) (w z : PhasePoint)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    P.f t w ≤ (P.f t z + η * Gaussian.G.f z) *
      Real.exp (P.ratioConst * ‖w-z‖^2 / η) := by
  have hp := P.nonneg t ht z
  have hg := Gaussian.pos z
  by_cases h : P.f t w = 0
  · rw [h]; positivity
  have hw : ‖w‖ ≤ P.c₀ := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg w.2))
      (le_add_of_nonneg_left (norm_nonneg w.1))).trans (P.support t ht w h)
  exact (P.taylor_regularized ht w z (mul_pos hη hg)).trans
    (mul_le_mul_of_nonneg_left (P.ratio_aux hw hη hη') (by positivity))

end VP.ClassicalDensity

namespace VP.Picard.Initial
variable (I : Initial) {T t η : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)

def auxiliary (h : t ∈ Icc 0 T) (hη : 0 < η) :=
  (I.atTime ht hT h).mix Gaussian.G hη.le

theorem single_ratio (h : t ∈ Icc 0 T) (hη : 0 < η) (hη' : η ≤ 1)
    (y z : PhasePoint) {e : ℝ} (he : ‖(I.ref ht hT).Φ t y - z‖ ≤ e) :
    I.p y ≤ (I.auxiliary ht hT h hη).f z *
      Real.exp (η + I.full.ratioConst * e^2 / η) := by
  let w := (I.ref ht hT).Φ t y
  have hx : t ∈ Icc 0 I.T₀ := Icc_subset_Icc_right hT h
  have hc := I.full.ratioConst_pos
  have hp := I.full.nonneg t hx z
  have hg := Gaussian.pos z
  have he' : ‖w-z‖^2 ≤ e^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [← I.conserved ht hT h y]
  change I.full.f t w ≤ (I.full.f t z + η * Gaussian.G.f z) / (1 + η) * _
  apply (I.full.gaussian_majorant hx w z hη hη').trans
  rw [Real.exp_add,mul_comm (Real.exp η),← mul_assoc]
  let p := I.full.f t z + η * Gaussian.G.f z
  calc
    _ = (p / (1+η)) * Real.exp (I.full.ratioConst * ‖w-z‖^2 / η) * (1+η) := by
      unfold p; field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' hc.le) hη.le)) (by
        unfold p; positivity))
      (by simpa [add_comm] using Real.add_one_le_exp η) (by positivity) (by positivity)

end VP.Picard.Initial
end
end NewtonI

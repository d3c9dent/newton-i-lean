import NewtonI.Net.Windows

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

def factor (k : ℕ) := 2*(k:ℝ)^2
def radius (k : ℕ) (N d : ℝ) := (factor k*d^2/N)^((1:ℝ)/3)
def speed (p d U : ℝ) := max (p/d) U
variable {k : ℕ} {N d U p c S : ℝ}

lemma factor_one (hk : 0 < k) : 1 ≤ factor k := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact le_trans (by norm_num : (1:ℝ) ≤ 2)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h))

lemma radius_pos (hk : 0 < k) (hn : 0 < N) (hd : 0 < d) : 0 < radius k N d := by
  have := zero_lt_one.trans_le (factor_one hk)
  unfold radius
  positivity

lemma cube (hk : 0 < k) (hn : 0 < N) (hd : 0 < d) :
    (radius k N d)^3 = factor k*d^2/N := by
  have := zero_lt_one.trans_le (factor_one hk)
  exact rpow_third_cube (by positivity : 0 ≤ factor k*d^2/N)

lemma speed_le (hc : 1 ≤ c) (hd : 0 < d) (hd' : d ≤ 1) (hs : 0 < S)
    (hp : 0 < p) (hu : S ≤ U) (he : p^3 = c*d^2*S^3) :
    p*speed p d U ≤ c^2*U^2 := by
  have hh := zero_lt_one.trans_le hc
  have hu' := hs.trans_le hu
  rw [speed,mul_max_of_nonneg _ _ hp.le]
  refine max_le ?_ ?_
  · rw [← mul_div_assoc,div_le_iff₀ hd,← sq]
    apply (pow_le_pow_iff_left₀ (sq_nonneg p) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
    rw [← pow_mul,pow_mul' p 2 3,he]
    calc (c*d^2*S^3)^2 = c^2*S^6*d^4 := by ring
         _ ≤ c^6*U^6*d^3 := mul_le_mul
           (mul_le_mul (pow_le_pow_right₀ hc (by decide)) (pow_le_pow_left₀ hs.le hu _)
             (by positivity) (by positivity))
           (pow_le_pow_of_le_one hd.le hd' (by decide)) (by positivity) (by positivity)
         _ = (c^2*U^2*d)^3 := by ring
  · have ha : p ≤ c*U := by
      apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
      rw [he,mul_pow]
      exact mul_le_mul ((mul_le_of_le_one_right hh.le (pow_le_one₀ hd.le hd')).trans
        (le_self_pow₀ hc (by decide))) (pow_le_pow_left₀ hs.le hu _) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right ha hu'.le).trans (by
      rw [mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide)) (sq_nonneg _))

lemma speed_window (K : ℕ) (hc : 1 ≤ c) (hd : 0 < d) (hn : 0 < N)
    (hp : 0 < p) (he : p^3 = c*d^2/N) (U : ℝ) :
    window N (speed p d U) K ≤ C₂ K*d := by
  have hs : 0 < speed p d U := (div_pos hp hd).trans_le (le_max_left _ _)
  have h₁ : 1 ≤ N*(p/d)^3*d := by
    rw [div_pow,he]
    field_simp
    exact hc
  have h₂ : 1 ≤ N*(speed p d U)^3*d :=
    h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) hn.le) hd.le)
  rw [window,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (C₂_pos K).le]

end
end NewtonI.Net

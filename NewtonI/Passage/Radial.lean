import NewtonI.Passage.Far

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

def kepler (d : ℝ) := P.S * d^((2:ℝ)/3)
def radial (t : ℝ) := P.p + P.Q*|t-P.τ| + P.kepler |t-P.τ|

lemma kepler_cube {d : ℝ} (hd : 0 ≤ d) : P.kepler d ^ 3 = P.m*d^2 := by
  rw [kepler,mul_pow,show P.S^3 = P.m from scale_cube _ ,← Real.rpow_mul_natCast hd]
  norm_num

lemma kepler_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ P.kepler d := by
  exact mul_nonneg P.SS.le (Real.rpow_nonneg hd _)

lemma elapsed (ht : t ∈ P.J₀) : |t-P.τ| ≤ P.T := by
  exact abs_le.mpr ⟨by linarith [ht.1,P.nearest.2,P.duration],
    by linarith [ht.2,P.nearest.1,P.duration]⟩

lemma lower (ht : t ∈ P.J₀) :
    P.Q*|t-P.τ| ≤ 120*P.r t ∧ P.m*(t-P.τ)^2 ≤ 3200*P.r t^3 := by
  by_cases hf : P.Far
  · have he := P.elapsed ht
    have hh := (P.far_radius hf ht).1
    have hk : |t-P.τ| ≤ 1 := by linarith [P.short]
    constructor
    · linarith [mul_le_mul_of_nonneg_left he P.QQ.le,P.far_base hf,P.rr ht]
    · have h := pow_le_pow_left₀ (abs_nonneg _) hk 2
      rw [sq_abs,one_pow] at h
      linarith [P.far_mass hf,mul_le_mul_of_nonneg_left h P.mm.le,
        pow_le_pow_left₀ (div_nonneg (P.rr P.zero).le (by norm_num)) hh 3,P.mm]
  · obtain ⟨h,h'⟩ := lower_radius P.orbit (P.fast_test hf) ht P.nearest (P.minimal _ ht)
    exact ⟨by linarith [mul_le_mul_of_nonneg_right (P.a_lower hf) (abs_nonneg (t-P.τ))],h'⟩

theorem radial_lower (ht : t ∈ P.J₀) : P.radial t ≤ 136 * P.r t := by
  have h : P.kepler |t-P.τ| ≤ 15*P.r t := by
    have hr := P.rr ht
    apply (pow_le_pow_iff_left₀ (P.kepler_nonneg (abs_nonneg _)) (by positivity)
      (show 3 ≠ (0:ℕ) by decide)).mp
    rw [P.kepler_cube (abs_nonneg _),sq_abs]
    linarith [(P.lower ht).2,pow_pos hr 3]
  unfold radial
  linarith [(P.lower ht).1,P.minimal t ht]

theorem radial_upper (ht : t ∈ P.J₀) : P.r t ≤ 12*P.M * P.radial t := by
  have ha := P.kepler_nonneg (abs_nonneg (t-P.τ))
  have hd := mul_nonneg P.QQ.le (abs_nonneg (t-P.τ))
  have hs := mul_le_mul_of_nonneg_right P.support P.pp.le
  have hs' := mul_le_mul_of_nonneg_right P.support ha
  have hs'' := mul_nonneg P.MM.le hd
  unfold radial
  by_cases hf : P.Far
  · linarith [(P.far_radius hf ht).2,(P.far_radius hf P.nearest).1,P.pp]
  rcases upper_radius P.orbit (P.fast_test hf) ht P.nearest with h|h|h
  · linarith [P.pp]
  · linarith [mul_le_mul_of_nonneg_right (P.a_upper hf) (abs_nonneg (t-P.τ)),P.pp]
  · have h₁ : P.r t ≤ 6*P.kepler |t-P.τ| := by
      apply (pow_le_pow_iff_left₀ (P.rr ht).le (by positivity) (show 3 ≠ (0:ℕ) by decide)).mp
      rw [mul_pow,P.kepler_cube (abs_nonneg _),sq_abs]
      linarith [mul_nonneg P.mm.le (sq_nonneg (t-P.τ))]
    linarith [P.pp]

theorem trueH (hp : P.p < P.T*P.Q/2) (ht : t ∈ P.J₀) :
    P.Q^2/30 ≤ energy P.m (P.y t) (P.v t) ∧
    energy P.m (P.y t) (P.v t) ≤ (P.M*P.Q)^2 :=
  P.positive_energy (fun hf => by linarith [P.far_base hf,(P.far_radius hf P.nearest).1]) ht

end Arc

end
end NewtonI.Passage

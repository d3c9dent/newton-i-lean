import NewtonI.Single.Axis

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single


def lineCost (R p : ℝ) := 8 * (257 * unitBallVolumeR3) * (4*(2*R+3))^2 * p

variable {R a : ℝ} {F : Set R3}

lemma segment (Y : R3) {v : R3} (p : ‖v‖ ≤ R) (h : a ≤ 1)
    (m : ∃ c : ℝ, ‖v-c • Y‖ ≤ a) :
    ∃ t ∈ Icc (-(R+1)) (R+1), ‖v-t • (‖Y‖⁻¹ • Y)‖ ≤ a := by
  obtain ⟨c,k⟩ := m
  have b : |c*‖Y‖| ≤ R+1 := by
    rw [abs_mul,abs_of_nonneg (norm_nonneg _),←Real.norm_eq_abs,←norm_smul]
    apply (norm_le_norm_sub_add _ v).trans
    rw [norm_sub_rev,add_comm]
    exact add_le_add p (k.trans h)
  refine ⟨_,abs_le.mp b,?_⟩
  by_cases h : Y = 0
  · simpa [h] using k
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]
  exact k

lemma line_price (hR : 0 < R) (ha : 0 < a) (h : a ≤ 1)
    (Y : R3) (k : ∀ v ∈ F, ∃ c : ℝ, ‖v-c • Y‖ ≤ a) :
    roughPinVelocityLaw R F ≤ ENNReal.ofReal (lineCost R a) := by
  let d := 2*R+3
  have dp : 0 < d := by unfold d; positivity
  let W := ‖Y‖⁻¹ • Y
  have w : ‖W‖ ≤ 1 := by
    by_cases e : Y = 0
    · simp [W,e]
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have b := roughPin_ordinary_hit (C:=R) (a:=-(R+2)) (I:=Icc (-(R+1)) (R+1))
    (X:=fun v _ => v) (Z:=fun t => t • W) ha h (inv_pos.mpr dp) (show (0:ℝ) ≤ 1 by norm_num)
  have r := b (by
    intro x y t ht
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (inv_mul_le_iff₀ dp).mpr (by rw [mul_one,abs_le];unfold d;constructor <;> linarith [ht.1,ht.2]))
    (by intros;rw [sub_self,norm_zero];positivity)
    (by
      intros t ht u hu
      rw [←sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right w (abs_nonneg _))
  rw [div_inv_eq_mul,div_one,show (2:ℝ)+2*1=4 by norm_num] at r
  apply le_trans _ r
  apply measure_mono_ae
  have e : ∀ᵐ v ∂roughPinVelocityLaw R, v ∈ closedBall (0:R3) R :=
    by
      unfold roughPinVelocityLaw
      rw [ae_iff]
      exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem isClosed_closedBall.measurableSet))
  filter_upwards [e] with v hv hv'
  obtain ⟨t,ht,p⟩ := segment Y (mem_closedBall_zero_iff.mp hv) h (k v hv')
  exact ⟨t,ht,(by linarith only [ht.1,le_abs_self (t - -(R+2))]),p⟩

end
end NewtonI.Coarse.Single


import NewtonI.Passage.Boosted

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

open Weights

def depthFraction (κ : ℝ) (n : ℕ) := Real.sqrt (Real.log n / (n:ℝ)^(7/30-200*κ))
def shallow (κ K : ℝ) (n : ℕ) := 1 / Real.sqrt ((n:ℝ)^κ) + 2*K*depthFraction κ n

variable {κ H M T ρ K : ℝ} {n : ℕ}

theorem depthFraction_limit (h : 200*κ < 7/30) :
    Tendsto (depthFraction κ) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_atTop (sub_pos.mpr h)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).sqrt
  unfold depthFraction; simpa [depthFraction,comp_def] using he

theorem shallow_limit (hk : 0 < κ) (h : 200*κ < 7/30) (K : ℝ) :
    Tendsto (shallow κ K) atTop (𝓝 0) := by
  have hf := (depthFraction_limit h).const_mul (2*K)
  have he := ((tendsto_rpow_neg_atTop hk).comp tendsto_natCast_atTop_atTop).sqrt
  unfold shallow; simpa [shallow,comp_def,Real.rpow_neg,Real.sqrt_inv] using he.add hf

lemma depthFraction_identity (hn : 3 ≤ (n:ℝ)) (κ : ℝ) :
    ((n:ℝ)^κ)^100 * Real.sqrt (Real.log n*(n:ℝ)^(0.1:ℝ)/n) =
      depthFraction κ n * scale n := by
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_pos_of_three_le hn
  have hs : 0 < n := by exact_mod_cast hp
  have hf : 0 ≤ depthFraction κ n := Real.sqrt_nonneg _
  apply (pow_left_inj₀ (by positivity) (mul_nonneg hf (scale_pos hs).le)
    (show 2 ≠ (0:ℕ) by decide)).mp
  unfold depthFraction scale
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le]
  have he : (n:ℝ)^(κ * ↑(100:ℕ) * ↑(2:ℕ)) * (n:ℝ)^(0.1:ℝ) / n =
      (n:ℝ)^(-(1:ℝ)/3 * ↑(2:ℕ)) / (n:ℝ)^(7/30-200*κ) := by
    rw [← Real.rpow_add hp,← Real.rpow_sub hp]
    conv_lhs => rhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_sub hp]
    congr 1
    push_cast
    ring
  linear_combination Real.log n * he

namespace Arc
variable (P : Arc) {a : Parameters} (E : Extra (P.pulse a))

def ImpulseStop := P.I ≤ P.b^100 * Real.sqrt ((P.pulse a).Z*E.w/P.n)
def DepthStop (df : ℝ) := (P.pulse a).φ E.w * P.θ ≤ (P.n:ℝ)^df

lemma small_I (hb : P.b = (P.n:ℝ)^κ) (hi : P.ImpulseStop E)
    (hw : E.w ≤ (P.n:ℝ)^(0.1:ℝ)) :
    P.I ≤ depthFraction κ P.n * P.Q := by
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.sample
  have hl := log_pos_of_three_le P.sample_three
  have hz : (P.pulse a).Z ≤ Real.log P.n :=
    mul_le_of_le_one_left hl.le a.one
  apply hi.trans
  rw [hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left P.nonbinary.le
    (show 0 ≤ depthFraction κ P.n from Real.sqrt_nonneg _))
  rw [S,← depthFraction_identity P.sample_three]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul hz hw E.w_pos.le hl.le) hn.le)) (by positivity)

theorem shallow_bound (hb : P.b = (P.n:ℝ)^κ) (hi : P.ImpulseStop E)
    (hw : E.w ≤ (P.n:ℝ)^(0.1:ℝ)) (hf : depthFraction κ P.n ≤ 1) :
    P.θ ≤ shallow κ P.K P.n := by
  have he := P.depth_small (P.small_I E hb hi hw) hf
  rw [hb] at he
  exact he

theorem depth {df : ℝ} (hb : P.b = (P.n:ℝ)^κ) (hi : P.ImpulseStop E)
    (hd : P.DepthStop E df) (hf : depthFraction κ P.n ≤ 1)
    (hs : shallow κ P.K P.n ≤ 1) (hp : 0 ≤ df) : P.θ ≤ (P.n:ℝ)^df := by
  rcases le_total E.w ((P.n:ℝ)^(0.1:ℝ)) with h|h
  · exact ((P.shallow_bound E hb hi h hf).trans hs).trans
      (Real.one_le_rpow (by linarith [P.sample_three]) hp)
  · unfold DepthStop Pulse.φ at hd
    rw [ramp_high (P.pulse a).φ_order h,one_mul] at hd
    exact hd
end Arc

end
end NewtonI.Passage

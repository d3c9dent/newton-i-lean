import NewtonI.Passage.Lemma
import NewtonI.Weights.Tracked

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

open Weights
theorem geometry (a₀ : Parameters) {C : ℝ} (hc : 120 ≤ C) (ht : 2 ≤ C*P.T)
    (hv : P.V ≤ C) (hd : P.θ ≤ C) : Geometry (P.pulse a₀) P.τ C := by
  have hm : P.M ≤ C := by
    have h := P.V_ge.trans hv
    unfold Arc.C at h
    linarith [mul_nonneg P.HH P.MM.le,P.MM]
  refine ⟨by linarith,P.nearest,P.minimal,?_,?_,?_,?_,?_,?_⟩
  · rw [P.pulse_Q]
    exact P.r₀.trans (mul_le_mul_of_nonneg_right hm P.QQ.le)
  · rw [Pulse.depth,P.pulse_Q]; exact hd
  · intro t h
    rw [P.pulse_Q]
    exact (P.lower h).1.trans (mul_le_mul_of_nonneg_right hc (P.rr h).le)
  · intro t h
    rw [P.pulse_Q]
    exact (P.radial_comparable h).2.trans (mul_le_mul_of_nonneg_right hv
      (add_nonneg P.pp.le (mul_nonneg P.QQ.le (abs_nonneg _))))
  · intro t h
    rw [P.pulse_Q]
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.speed_scale h).1 (by linarith : 0 ≤ C))
    linarith [mul_le_mul_of_nonneg_right ht P.QQ.le]
  · intro t h
    rw [P.pulse_Q]
    exact (P.speed_scale h).2.trans (mul_le_mul_of_nonneg_right hv P.QQ.le)

theorem geometry_of_stops {a : Parameters} (E : Extra (P.pulse a)) {C κ df : ℝ}
    (hb : P.b = (P.n:ℝ)^κ) (hp : 0 ≤ df) (hl : df ≤ κ)
    (hi : P.ImpulseStop E) (hd : P.DepthStop E df)
    (hf : depthFraction κ P.n ≤ 1) (hs : shallow κ P.K P.n ≤ 1)
    (hc : 120 ≤ C) (ht : 2 ≤ C*P.T) (hu : 2*P.C*P.b ≤ C) :
    Geometry (P.pulse a) P.τ C := by
  have he := P.depth E hb hi hd hf hs hp
  have h₁ := P.V_upper hb he hl
  have h₂ : P.b ≤ C := (le_mul_of_one_le_left P.b_pos.le
    (show 1 ≤ 2*P.C by linarith [P.C_large])).trans hu
  apply P.geometry a hc ht (h₁.trans hu)
  apply he.trans
  rw [hb] at h₂
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [P.sample_three] : 1 ≤ (P.n:ℝ)) hl).trans h₂

end Arc

end
end NewtonI.Passage

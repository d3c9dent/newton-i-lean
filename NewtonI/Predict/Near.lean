import NewtonI.Predict.Motion
import NewtonI.Predict.Load
import NewtonI.Predict.Barrier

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

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}
namespace Hard
variable (L : Hard P bg e t)
include L

lemma tidal (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N) :
    ‖∫ r in max t 0..u, P.P.F e.l e.r r‖ ≤ P.N^(-(3:ℝ)/10) := by
  have hn := P.nn
  have hw := L.toBudget.wp
  have hd := L.toBudget.width_pos
  have sub := uIcc_subset_Icc L.anchor hu
  have m : ∀ r ∈ uIoc (max t 0) u,
      ‖P.P.F e.l e.r r‖ ≤ slack bg A * (2 * slack bg A * width P.N) := by
    intro r hr
    have hm := uIoc_subset_uIcc hr
    have hy := sub hm
    exact ((P.P.orbit e.ne).bound r hy).trans (mul_le_mul L.tide
      (L.tiny hy ((Kepler.Arc.abs_sub_mono hm).trans hs)) (norm_nonneg _) hw.le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const m).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have h : 2*slack bg A^2 ≤ slack bg A^3 := by
    rw [pow_succ (slack bg A) 2,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (show 2 ≤ slack bg A by linarith only [L.big]) (sq_nonneg (slack bg A))
  rw [show slack bg A * (2*slack bg A*width P.N) * width P.N =
        2*slack bg A^2 * (P.N^(-(1:ℝ)/4) * P.N^(-(1:ℝ)/4)) by unfold width;ring,
      ←Real.rpow_add hn]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (L.toBudget.absorb (by decide)
    (by norm_num))

lemma input (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N) :
    Slow.Input (max t 0) u (diffX P e t) (diffV P e t) (diffF P e t)
      (3*P.N^(-(3:ℝ)/10)) := by
  have z := uIcc_subset_Icc L.anchor hu
  have hn := P.nn
  refine ⟨by positivity,cx.mono z,cv.mono z,cf.mono z,?_,fun _ h => position L.anchor (z h),?_⟩
  · rw [diffX,L.start.1,sub_self,norm_zero]; positivity
  intro r hr
  rw [primitive L.anchor (z hr),diffV,L.start.2,sub_self,zero_add]
  have b := (P.proposition_local L.stop).primitive _ L.heavy
  refine (norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (b _ (z hr)) (b _ L.anchor)))
    (L.tidal (z hr) ((Kepler.Arc.abs_sub_mono hr).trans hs)) |>.trans_eq ?_)
  ring_nf

lemma comparison (hu : u ∈ P.P.J) (hs : |u-max t 0| ≤ width P.N)
    (h : ∀ r ∈ uIcc (max t 0) u, ‖diffX P e t r‖ ≤ ‖P.P.y e.l e.r r‖ / 2) :
    ‖diffV P e t u‖ + (∫ r in uIcc (max t 0) u, ‖diffF P e t r‖) ≤ width P.N := by
  let U := P.arc L.stop L.passing
  have ha : max t 0 ∈ U.J₀ := L.anchor
  have hb : u ∈ U.J₀ := hu
  let F := fee U ha hb
  have q : U.θ ≤ depth P := by rw [show U.θ = _ from P.arc_theta L.stop L.passing];exact L.theta
  have hm : |max t 0 - U.τ| ≤ slack bg A * U.h := by
    unfold Passage.Arc.h
    rw [show U.Q = _ from P.arc_Q L.stop L.passing]
    exact L.centre
  refine (one_centre F (L.input hu hs) (by rw [diffX,L.start.1,sub_self]) ?_).trans
    (L.toBudget.cost (F.M_nn _) (fee_initial ha hb (q.trans L.small) L.toBudget.wp hm)
      (fee_centre ha hb q L.low))
  intro r hr
  have z := uIcc_subset_Icc L.anchor hu hr
  have hstop := L.stop_small.trans (div_le_div_of_nonneg_right (L.min_radius z) (by norm_num))
  rw [diffF,exact_force]
  exact field_change (inv_pos.mpr P.nn) (P.P.rr e.ne z) hstop (h _ hr)

end Hard

end
end NewtonI.Predict



import NewtonI.Pair.Volume

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Pair

lemma cube_gap (ha : 0 ≤ a) (hl : a ≤ b) :
    b^3 - a^3 ≤ 2 * b * (b^2 - a^2) := by
  have hb := ha.trans hl
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ b^2 + (b-a)*a by exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) ha))]

def shell (a d : ℝ) := {v : R3 | a ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ a+d}

lemma shell_volume (ha : 0 ≤ a) (hd : 0 ≤ d) (h : Real.sqrt (a+d) ≤ K) :
    volume (shell a d) ≤ ENNReal.ofReal (ballC * (2*K*d)) := by
  let r := Real.sqrt a
  let s := Real.sqrt (a+d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have le : r ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_right hd)
  have sub : shell a d ⊆ closedBall (0:R3) s \ ball 0 r := by
    intro v hv
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact ⟨Real.le_sqrt_of_sq_le hv.2,Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hv.1⟩⟩
  have sub' : ball (0:R3) r ⊆ closedBall 0 s :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall le)
  apply (measure_mono sub).trans
  rw [measure_sdiff sub' measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    ColdMeanField.volume_closedBall_R3 _ hs,ColdMeanField.volume_ball_R3 _ hr,
    tsub_le_iff_right,← ENNReal.ofReal_add (mul_nonneg ballC_pos.le (by have := (Real.sqrt_nonneg _).trans h; positivity)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_le_iff_le_add]
  change ballC*s^3 - ballC*r^3 ≤ ballC*(2*K*d)
  rw [← mul_sub]
  have gap : s^2 - r^2 = d := by
    rw [show s^2 = a+d from Real.sq_sqrt (by positivity),
      show r^2 = a from Real.sq_sqrt ha,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ ballC_pos.le
  apply (cube_gap hr le).trans
  rw [gap]
  exact mul_le_mul_of_nonneg_right (by linarith [show s ≤ K from h]) hd

/-- The annulus is measured at fixed relative position, before integrating
positions. This retains the factor q² even for unbounded relative speeds. -/
def window (m p q M : ℝ) : Set PhasePoint :=
  {z | p ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 16*p ∧ z.2 ∈ shell (4*m*‖z.1‖⁻¹) (2*(M*q)^2)}

lemma window_meas (m p q M : ℝ) : MeasurableSet (window m p q M) := by
  unfold window shell
  simp only [mem_ofPred_eq]
  exact (measurableSet_le measurable_const measurable_fst.norm).inter
    ((measurableSet_le measurable_fst.norm measurable_const).inter
      ((measurableSet_le (measurable_const.mul measurable_fst.norm.inv)
        (measurable_snd.norm.pow_const 2)).inter (measurableSet_le
          (measurable_snd.norm.pow_const 2) ((measurable_const.mul measurable_fst.norm.inv).add
            measurable_const))))

def fall (m p : ℝ) := Real.sqrt (m*p⁻¹)

lemma fall_sq (hm : 0 ≤ m) (hp : 0 < p) : fall m p ^ 2 = m*p⁻¹ :=
  Real.sq_sqrt (by positivity)

lemma shell_speed (hm : 0 ≤ m) (hp : 0 < p) (hr : p ≤ a)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : q ≤ fall m p) :
    Real.sqrt (4*m*a⁻¹ + 2*(M*q)^2) ≤ 2*(M+1)*fall m p := by
  have h := mul_le_mul_of_nonneg_left (inv_anti₀ hp hr) hm
  have t := pow_le_pow_left₀ (mul_nonneg hM hq) (mul_le_mul_of_nonneg_left hb hM) 2
  have hf : 0 ≤ fall m p := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow _ (fall m p),fall_sq hm hp]
  rw [mul_pow M (fall m p),fall_sq hm hp] at t
  nlinarith only [h,t,mul_nonneg (show 0 ≤ 2*M^2+8*M by positivity)
    (show 0 ≤ m*p⁻¹ by positivity)]

end
end NewtonI.Descent


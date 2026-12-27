import CoulombR3.Section3.VolumeBridge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


lemma Mark.near {l : ℝ} (m : Mark N R z)
    (h : rate N a l A s (t,z) ≠ 0) (e : s ≤ T) (tp : 0 < T) (ap : 0 < a)
    (b : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (y : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    (t,z') ∈ FreePin.box a T (R+4) ∧
    boxScaleP0 N d + ‖z'.1‖ ≤ (R+4)*(‖z.1‖+boxScaleP0 N d) ∧
    bridgeScale N d R z' ≤ (R+4)*scale N z := by
  have n := m.npos
  have r := m.rpos
  have q := m.qp
  have pp := boxScaleP0_pos (d:=d) n
  have l := b.trans m.low
  have u := l.trans m.q1
  obtain ⟨c,j,k⟩ := m.cast_bound h e tp ap
  rw [Prod.norm_def,max_le_iff] at y
  have x₁ := (norm_le_norm_sub_add z'.1 (Restoration.castPin t z).1).trans (add_le_add y.1 j)
  have x₂ := (norm_le_norm_sub_add z'.2 (Restoration.castPin t z).2).trans (add_le_add y.2 k)
  refine ⟨⟨c,?_,?_⟩,?_,?_⟩
  · change z'.1 ∈ FreePin.ball (FreePin.B (R+4))
    simp only [FreePin.ball,Metric.mem_closedBall,dist_zero_right,FreePin.B]
    nlinarith [mul_le_mul_of_nonneg_left m.max (by positivity : 0 ≤ 1+R)]
  · change z'.2 ∈ FreePin.ball (R+4)
    simp only [FreePin.ball,Metric.mem_closedBall,dist_zero_right]
    nlinarith [m.q1]
  · nlinarith [m.pos]
  · refine max_le (by linarith) (max_le (by nlinarith [m.low]) ?_)
    rw [div_le_iff₀ (by positivity)]
    have h₁ : boxScaleP0 N d + ‖z'.1‖ ≤ (R+4)*(‖z.1‖+boxScaleP0 N d) := by
      nlinarith [m.pos]
    refine h₁.trans ?_
    rw [mul_assoc,mul_comm (scale N z)]
    exact mul_le_mul_of_nonneg_left (by linarith [m.rq]) (by positivity)

lemma Mark.reach {l : ℝ} (m : Mark N R z)
    (h : rate N a l A s (t,z) ≠ 0) (tp : 0 < T) (ap : 0 < a)
    (y : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d)
    (x : boxScaleP0 N d + ‖z'.1‖ ≤ (R+4)*(‖z.1‖+boxScaleP0 N d)) :
    boxScaleP0 N d + bridgeReach (t,z') ≤ (R+4)*(‖z.1‖+boxScaleP0 N d) := by
  have r := m.rpos
  have pp := boxScaleP0_pos (d:=d) m.npos
  have f : |min t 0| ≤ band N a z := by
    rcases supported h tp with j|j
    · exact j.2
    simpa [min_eq_right j.1.le] using (m.band_pos ap).le
  have g : band N a z * scale N z ≤ ‖z.1‖ := (le_div_iff₀ m.qp).mp (min_le_right ..)
  have v : ‖z'.2‖ ≤ 2*boxScaleP0 N d + R*scale N z :=
    (norm_le_norm_sub_add z'.2 z.2).trans (add_le_add ((norm_snd_le _).trans y) m.uq)
  unfold bridgeReach
  simp only [add_max]
  refine max_le x ?_
  have a₀ : 0 ≤ min 1 |min t 0| := le_min zero_le_one (abs_nonneg _)
  have e := mul_le_mul_of_nonneg_left v a₀
  have j := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) |min t 0|) pp.le
  have k := mul_le_mul_of_nonneg_right ((min_le_right (1:ℝ) _).trans f) m.qp.le
  nlinarith only [e,j,mul_le_mul_of_nonneg_left (k.trans g) r.le,pp,m.pos,mul_pos r pp]

theorem Mark.bridge_cost (m : Mark N R z)
    (e : s ≤ T) (tp : 0 < T) (ap : 0 < a) (p : 0 < A) (dp : 0 ≤ d)
    (f : N^(-(1/2:ℝ)-d) ≤ ‖z.1‖) (b : boxScaleP0 N d ≤ N^(-(1/3:ℝ)))
    (y : ‖z' - Restoration.castPin t z‖ ≤ 2*boxScaleP0 N d) :
    rate N a (blockLen T N) A s (t,z) ≤
      ENNReal.ofReal (surcharge N d T a R A) * bridge N d R a T (t,z') := by
  by_cases h : rate N a (blockLen T N) A s (t,z) = 0
  · rw [h]; exact bot_le
  obtain ⟨c,x,u⟩ := m.near h e tp ap b y
  have n := m.npos
  have qp := m.qp
  have rp := m.pos
  have pp := boxScaleP0_pos (d:=d) n
  have sp := bridgeScale_pos n d R z'
  have lp := log_pos_of_three_le m.big
  have h₀ := markFee_pos tp ap m.rpos p
  have k := bridge_ratio (by linarith [m.big] : 1 ≤ N) dp f qp m.rad (reach_nn _) (m.reach h tp ap y x) sp.le u
  have cmp := compare_price (by positivity) (by positivity [reach_nn (t,z')]) lp h₀ k
  refine (m.point tp ap p s t).trans ?_
  rw [bridge,ite_eq_left c,←ENNReal.ofReal_mul (by unfold surcharge bridgeFee; positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine cmp.trans_eq ?_
  unfold surcharge bridgeFee
  dsimp only
  ring

end
end CoulombR3.Section3.TreeVolume

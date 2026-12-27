import CoulombR3.Section3.CoordinatesBudget
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open PinMoment
variable {N X Y P η δ K J x y e d A C σ α ε w b : ℝ}

variable {p : LocalTestParams}
def feed (α σ N : ℝ) := N^(-min α σ/2)
def lateFee (p : LocalTestParams) (C α σ A ε d N : ℝ) :=
  finalFee p C (feed α σ N) A ε α N (d * Real.log N)

theorem near_le (nn : 1 ≤ N) (c : 0 ≤ C)
    (h : p.chi/5 ≤ min α σ) :
    nearFee p C (feed α σ N) N + thin p N ≤
      (84*gain (2*C)*C+8)*N^(-p.chi/10) := by
  have pc : 0 < p.chi := by unfold LocalTestParams.chi; positivity [p.hnu_pos]
  let q := N^(-p.chi/10)
  have a : feed α σ N ≤ q := Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  have b : D₀ p N ≤ 4*q :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn (by linarith)) (by norm_num)
  have g := gain_nn c
  have u : rem C (D₀ p N) (feed α σ N) * C ≤ gain (2*C) * (42*q) * C := by
    unfold rem
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) g) c
  have v : N^(-p.nu) ≤ q :=
    Real.rpow_le_rpow_of_exponent_le nn (by unfold LocalTestParams.chi; linarith [p.hnu_pos])
  have t : N^(-p.chi/2) ≤ q := Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  change _ ≤ _ * q
  unfold nearFee tariff thin
  linarith only [u,v,t]

theorem late_bound (c : 0 ≤ C) (h : p.chi/5 ≤ min α σ) (e : 2*ε ≤ α/2)
    (a0 : 0 ≤ A) (d0 : 0 ≤ d) :
    ∀ᶠ N : ℝ in atTop, 0 ≤ lateFee p C α σ A ε d N ∧
      lateFee p C α σ A ε d N ≤ N^(-p.chi/20) := by
  have pc : 0 < p.chi := by unfold LocalTestParams.chi; positivity [p.hnu_pos]
  let K := 84*gain (2*C)*C+8
  have g := gain_nn c
  have kp : 0 ≤ K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    log_budget (show -p.chi/10 < -p.chi/20 by linarith)
      (show 0 ≤ d*K+32*A+1 by positivity) 1] with N nn l m
  have np : 0 < N := by linarith
  have lp := Real.log_pos nn
  let q := N^(-p.chi/10)
  have fq : feed α σ N ≤ q := Real.rpow_le_rpow_of_exponent_le nn.le (by linarith)
  have fn : 0 ≤ feed α σ N := by unfold feed; positivity
  have nq : N^(2*ε-α) ≤ q := Real.rpow_le_rpow_of_exponent_le nn.le
    (by linarith [(le_min_iff.mp h).1])
  have nn' : 0 ≤ nearFee p C (feed α σ N) N :=
    mul_nonneg (by norm_num) (tariff_nn c (by unfold D₀; positivity) fn (by positivity))
  unfold lateFee finalFee holeFee
  refine ⟨by unfold thin; positivity,?_⟩
  rw [pow_one] at m
  have mq := mul_le_mul_of_nonneg_right l (show 0 ≤ q by unfold q; positivity)
  have y := mul_le_mul_of_nonneg_left (near_le nn.le c h) (show 0 ≤ d * Real.log N by positivity)
  have z := mul_le_mul_of_nonneg_left nq (show 0 ≤ 32*A*Real.log N by positivity)
  apply le_trans _ m
  unfold K; unfold q at *
  linarith only [y,z,mq,fq]

end
end CoulombR3.Section3.Coordinates

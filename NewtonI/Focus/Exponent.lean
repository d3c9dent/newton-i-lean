import NewtonI.Repeat.Moments

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Focus
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Sym2
set_option maxRecDepth 3400
variable {p u v a b c N d g k h Z : ℝ}

def logCost (k : ℝ) := k*27648017
def power (k : ℝ) := 4*logCost k+2
def base (k : ℝ) := Real.exp (4*logCost k)*13940169^2

lemma base_pos (k : ℝ) : 0 < base k := by unfold base; positivity
lemma log_nn (hk : 0 ≤ k) : 0 ≤ logCost k := by unfold logCost; positivity
lemma power_ge (hk : 0 ≤ k) : 2 ≤ power k :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (log_nn hk))

lemma exp_bound (hu : 1 ≤ u) (hv : 0 ≤ v) (ha : a ≤ logCost k*(1+Real.log u))
    (hb : v ≤ 13940169*u) :
    Real.exp (4*a) * v^2 ≤ base k * u^power k := by
  have hp := zero_lt_one.trans_le hu
  calc
    _ ≤ Real.exp (4*(logCost k*(1+Real.log u))) * (13940169*u)^2 := by gcongr
    _ = _ := by
      rw [show 4*(logCost k*(1+Real.log u)) = 4*logCost k+Real.log u*(4*logCost k) by ring,
        Real.exp_add,base,power,Real.rpow_add hp,Real.rpow_two,Real.rpow_def_of_pos hp]
      ring

lemma scaled_power (hn : 1 ≤ N) (hd : 2*p*d ≤ g) :
    (N^d)^p ≤ Real.sqrt (N^g) := by
  rw [← Real.rpow_mul (zero_le_one.trans hn),Real.sqrt_eq_rpow,← Real.rpow_mul (zero_le_one.trans hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma slow (hn : 1 ≤ N) (hp : 0 ≤ p) (hd : 2*p*d ≤ g)
    (hu : 0 ≤ u) (hx : u ≤ 2*N^d) (hv : N^g ≤ v) :
    u^p / Real.sqrt v ≤ 2^p := by
  have hy := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) g
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (hy.trans_le hv))]
  apply (Real.rpow_le_rpow hu hx hp).trans
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hn) _)]
  exact mul_le_mul_of_nonneg_left ((scaled_power hn hd).trans (Real.sqrt_le_sqrt hv))
    (by positivity)

lemma fast (hp : 0 ≤ p) (hu : 0 ≤ u) (hx : u ≤ c*Real.exp h)
    (hc : 0 ≤ c) (hv : 1 ≤ v) :
    u^p / Real.sqrt v ≤ c^p * Real.exp (p*h) := by
  apply (div_le_self (Real.rpow_nonneg hu _) (Real.one_le_sqrt.mpr hv)).trans
  apply (Real.rpow_le_rpow hu hx hp).trans_eq
  rw [Real.mul_rpow hc (Real.exp_pos _).le,← Real.exp_mul,mul_comm h p]

end
end NewtonI.Focus

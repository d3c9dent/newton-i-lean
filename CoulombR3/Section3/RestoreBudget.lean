import CoulombR3.Section3.RestoreTail
import CoulombR3.Section3.RestorePair
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size
variable {N α β γ σ : ℝ}

def R (d N : ℝ) := N^(-(1/2:ℝ)+d)
lemma Rp (d : ℝ) (p : 0 < N) : 0 < R d N := Real.rpow_pos_of_pos p _

lemma trace_middle (dp : 0 < d) (cp : 0 < C) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, r ≤ (n:ℝ)^d →
      C * Real.sqrt (A*Real.log n*r/n) ≤ R d n := by
  obtain ⟨n₀,v⟩ := bulk_exists_log_pow_le_rpow dp 1 (C^2*A) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3] with n hn n3 r h
  have n1 : (3:ℝ) ≤ n := by exact_mod_cast n3
  have np : 0 < (n:ℝ) := by linarith
  have a := v _ hn
  rw [pow_one] at a
  have lp := log_pos_of_three_le n1
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) np.le)) cp.le) ?_
  rw [← Real.sqrt_sq cp.le,← Real.sqrt_mul (sq_nonneg C),Real.sqrt_le_iff]
  refine ⟨(Rp _ np).le,?_⟩
  unfold R
  rw [← Real.rpow_mul_natCast np.le]
  calc
    _ = C^2*A*Real.log n * (n:ℝ)^d/n := by ring
    _ ≤ (n:ℝ)^d * (n:ℝ)^d/n := by gcongr
    _ = _ := by
      rw [← Real.rpow_add np,← Real.rpow_sub_one np.ne']
      congr 1; push_cast; ring

lemma exp_mid (ap : 0 < α) : ∀ᶠ n : ℕ in atTop,
    ∀ t ≤ (1:ℝ), Real.exp (t/probeH n) ≤ (n:ℝ)^α := by
  have v := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [v.eventually (eventually_ge_atTop (1/α)),eventually_ge_atTop 3] with n h hn t ht
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < (n:ℝ) := by linarith
  have lp := log_pos_of_three_le n3
  have kp : 0 < probeH n := probeH_pos (by omega)
  change 1/α ≤ (Real.log n)^(1/5:ℝ) at h
  rw [Real.rpow_def_of_pos n0,Real.exp_le_exp,div_le_iff₀ kp]
  apply ht.trans
  convert (div_le_iff₀ ap).mp h using 1
  unfold probeH probeLog
  rw [mul_right_comm]
  congr 1
  conv => lhs; lhs; rw [← Real.rpow_one (Real.log n)]
  rw [← Real.rpow_add lp]; congr 1; ring

end
end CoulombR3.Section3.Restoration

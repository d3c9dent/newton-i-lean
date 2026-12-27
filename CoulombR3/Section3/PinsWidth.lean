import CoulombR3.Section3.PinsPoint
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


lemma intense_decay {N W p Q : ℝ} (hn : 1 < N) (hp : 0 < p) (hq : 0 < Q)
    (hl : W*Real.log N ≤ N^(1/10:ℝ))
    (hw : N^(7/10:ℝ) ≤ W*Real.log N*pulseAmp N p Q) :
    p*Q ≤ N^(-(4/5):ℝ) := by
  have np : 0 < N := by linarith
  unfold pulseAmp at hw
  rw [one_div,← div_eq_mul_inv] at hw
  rw [le_div_iff₀ (by positivity)] at hw
  have h := hw.trans hl
  have b : (p*Q)^2 ≤ N^(1/10:ℝ)/(N^(7/10:ℝ)*N) := by
    rw [le_div_iff₀ (by positivity)]
    convert h using 1; ring
  have eq : N^(1/10:ℝ)/(N^(7/10:ℝ)*N) = (N^(-(4/5):ℝ))^2 := by
    rw [← Real.rpow_mul_natCast np.le,show N^(7/10:ℝ)*N = N^((7/10:ℝ)+1) by rw [Real.rpow_add np,Real.rpow_one],
      ← Real.rpow_sub np]
    norm_num
  rw [eq] at b
  nlinarith [Real.rpow_pos_of_pos np (-(4/5):ℝ)]


lemma tight_width {N p Q ν χ : ℝ} (hN : 1 ≤ N) (hp : 0 < p) (hq : 0 < Q)
    (sc : N^(-(1/3:ℝ)+ν) ≤ Q) (theta : χ ≤ ν)
    (strong : p*Q ≤ N^(-(4/5):ℝ) ∨ N^(-χ) ≤ pulseTheta N p Q) :
    p / Q ≤ N^(-(2*ν)) := by
  have np := zero_lt_one.trans_le hN
  rcases strong with large|angular
  · calc
      p/Q = p*Q/Q^2 := by field_simp
      _ ≤ N^(-(4/5):ℝ)/(N^(-(1/3:ℝ)+ν))^2 := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast np.le,← Real.rpow_sub np]
        apply Real.rpow_le_rpow_of_exponent_le hN
        push_cast; linarith
  · unfold pulseTheta at angular
    rw [le_div_iff₀ (by positivity)] at angular
    calc
      p/Q ≤ 1/(N^(-χ)*N*Q^3) := by
        rw [le_div_iff₀ (by positivity)]
        convert angular using 1
        field_simp
      _ ≤ 1/(N^(-χ)*N*(N^(-(1/3:ℝ)+ν))^3) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast np.le,show N^(-χ)*N=N^(-χ+1) by
          rw [Real.rpow_add np,Real.rpow_one],← Real.rpow_add np,one_div,
          ← Real.rpow_neg np.le]
        apply Real.rpow_le_rpow_of_exponent_le hN
        push_cast; linarith

theorem shift_cost {T d : ℝ} (ht : 0 < T) (hd : 0 < d) :
    ∀ᶠ N : ℝ in atTop, ∀ ν ≥ d, 2 * N^d * N^(-(2*ν)) < blockLen T N := by
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_log_mul_rpow_small hd
    (by norm_num : (0:ℝ) ≤ 4) (show 0 < T/2 by positivity)] with N hn b ν hv
  have hp : 0 < N := by linarith
  have hc : (blockCount N:ℝ) ≤ 2*Real.log N := by
    unfold blockCount
    linarith [one_lt_log_of_three_le hn,Nat.ceil_lt_add_one (log_pos_of_three_le hn).le]
  unfold blockLen
  rw [lt_div_iff₀ (blockCount_pos hn),mul_assoc (2:ℝ) (N^d),← Real.rpow_add hp]
  calc
    _ ≤ 2*N^(-d)*(2*Real.log N) := by
      gcongr
      all_goals linarith
    _ = 4*Real.log N*N^(-d) := by ring
    _ < T := by linarith

theorem recent_cost (p : LocalTestParams) {A d : ℝ} (ha : 0 < A)
    (hd : d < p.nu) :
    ∀ᶠ N : ℝ in atTop, ∀ w : ℝ, N^(-p.a/2) < A*Real.log N*w →
      N^(-(1/1000:ℝ)) ≤ N^(-d)*w/4 := by
  have lp := p.hlam_lt
  norm_num at lp
  have ex : 0 < 1/1000 - p.a/2 - d := by rw [p.a_eq]; linarith [p.hnu_lt]
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_log_lt_power ex
    (show 0 < 4*A by positivity)] with N hn b w hw
  have h : 0 < N := by linarith
  have l := log_pos_of_three_le hn
  have y := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos h (-(1/1000:ℝ)))
  rw [← Real.rpow_add h,show 1/1000-p.a/2-d + -(1/1000:ℝ) = -d + (-p.a/2) by ring,
    Real.rpow_add h] at y
  apply le_of_mul_le_mul_left _ (show 0 < A*Real.log N by positivity)
  linarith [mul_lt_mul_of_pos_left hw (Real.rpow_pos_of_pos h (-d))]


end
end CoulombR3.Section3.Pins

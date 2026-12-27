import CoulombR3.Section2.RepeatMeasure
open MeasureTheory Set Filter
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section
def z (p : LocalTestParams) (N : ℝ) := N ^ (-p.chi/4)
def b (N : ℝ) := N ^ (-(1/10000:ℝ))
def cut (p : LocalTestParams) (N : ℝ) := N ^ (-(1/3:ℝ)+p.a/6)
structure Scales (p : LocalTestParams) (A H N : ℝ) : Prop where
  three : 3 ≤ N
  weak : N ^ (-p.a / 2) ≤ z p N
  order : b N ≤ z p N
  width : N ^ (-(3/100:ℝ)) ≤ b N ^ 2
  small : cut p N * N ^ (-p.a/2) + (N * cut p N ^ 2)⁻¹ ≤ z p N ^ 2 * N ^ (-(1/3:ℝ))
  total : A * Real.log N * N ^ (4*p.sigma) ≤ (b N)⁻¹
  tail : A * Real.log N * (2 * N ^ (-(1/1000:ℝ))) ≤ b N ^ 5
  trace : H * Real.sqrt (A * Real.log N * N ^ (4*p.sigma) / N) ≤ z p N ^ 2 * N ^ (-(1/3:ℝ))

theorem power {x y C : ℝ} (h : x < y) (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, C * N ^ x ≤ N ^ y := by
  obtain ⟨n,_,hn⟩ := eventually_const_mul_rpow_le h hc
  exact eventually_atTop.mpr ⟨n,hn⟩

set_option maxHeartbeats 1500000 in
theorem scales (p : LocalTestParams) {A H : ℝ} (ha : 0 < A) (hh : 0 < H) :
    ∀ᶠ N : ℝ in atTop, Scales p A H N := by
  have hc := p.chi_le_ten_neg4
  have hc' : p.chi ≤ 1/100000 := by
    unfold LocalTestParams.chi
    have := p.hnu_lt
    have h := p.hlam_lt
    norm_num at h
    linarith
  have hs := p.sigma_le_ten_neg10
  norm_num at hs
  have hw : -(1/3:ℝ)-p.a/3 < -p.chi/4*2 + -(1/3:ℝ) := by
    linarith [p.twelve_chi_le_five_a,p.chi_pos]
  filter_upwards [eventually_ge_atTop (3:ℝ),power hw (show (0:ℝ) ≤ 2 by norm_num),
    eventually_log_lt_power (show (0:ℝ) < 1/100000 by norm_num) ha,
    eventually_log_lt_power (show (0:ℝ) < 1/100000 by norm_num) (mul_pos two_pos ha),
    eventually_log_lt_power (show (0:ℝ) < 1/100000 by norm_num) (mul_pos (pow_pos hh 2) ha)]
    with N hn h2 hl hl2 hl3
  have hn1 : 1 ≤ N := by linarith
  have hn0 : 0 < N := by linarith
  constructor
  · exact hn
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [p.twelve_chi_le_five_a,p.chi_pos] :
      -p.a/2 ≤ -p.chi/4)
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -(1/10000:ℝ) ≤ -p.chi/4)
  · unfold b
    rw [← Real.rpow_mul_natCast hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · unfold cut z
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le,
      ← Real.rpow_add hn0,← Real.rpow_add hn0,mul_comm N (N ^ _),
      ← Real.rpow_add_one hn0.ne',← Real.rpow_neg hn0.le]
    norm_num
    convert h2 using 1
    rw [two_mul]
    congr 2 <;> ring
  · unfold b
    rw [← Real.rpow_neg hn0.le]
    refine (mul_le_mul_of_nonneg_right hl.le (Real.rpow_pos_of_pos hn0 _).le).trans ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · unfold b
    rw [← Real.rpow_mul_natCast hn0.le,show A * Real.log N * (2*N^(-(1/1000:ℝ))) =
      2*A * Real.log N * N^(-(1/1000:ℝ)) by ring]
    refine (mul_le_mul_of_nonneg_right hl2.le (Real.rpow_pos_of_pos hn0 _).le).trans ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · unfold z
    have hlp := Real.log_pos (show 1 < N by linarith)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hn0.le,
      ← Real.rpow_add hn0,← Real.rpow_mul_natCast hn0.le]
    rw [show H^2 * (A * Real.log N * N ^ (4*p.sigma) / N) =
      H^2*A*Real.log N*N^(4*p.sigma)/N by ring,div_le_iff₀ hn0]
    refine (mul_le_mul_of_nonneg_right hl3.le (Real.rpow_pos_of_pos hn0 _).le).trans ?_
    rw [← Real.rpow_add hn0,← Real.rpow_add_one hn0.ne']
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num
    linarith
end
end CoulombR3.Section2.Repeat

import CoulombR3.Section2.RoughHardPin
open Set SimpleGraph MeasureTheory Filter
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 1500000 in
theorem rough_rotation_scale {K P W C L G c M : ℝ}
    (hk : 0 < K) (hp : 0 < P) (hw : 0 ≤ W) (hc : 0 ≤ C)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (hcoef : 0 < c) (hm : 0 ≤ M) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let H := N ^ (-(1/4:ℝ))
    let p := P * δ ^ (150:ℝ)
    let η := p + G * (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    0 < δ ∧ 0 < H ∧ H ≤ δ ∧ 0 < p ∧ η ≤ δ^3 ∧
    ENNReal.ofReal (8 * (1024 / (δ/K)^2) * ((2+2*W)/c)^2 * (η/δ^3)) *
      ENNReal.ofReal M ≤ ENNReal.ofReal δ := by
  let A := P + G * (((K + K*(C+2))*L + P + K*(C+2))*L + K)
  let B := 8 * 1024 * K^2 * ((2+2*W)/c)^2 * A * M
  have td : Tendsto roughDelta atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3000)
  have tiny (k : ℝ) (n : ℕ) (hn : n ≠ 0) :
      ∀ᶠ N : ℝ in atTop, k * roughDelta N ^ n ≤ 1 :=
    ((td.pow n).const_mul k).eventually (ge_mem_nhds (by simp [hn]))
  filter_upwards [eventually_ge_atTop (1:ℝ),tiny A 4 (by decide),tiny B 1 (by decide)]
    with N hN hA hB
  intro δ H p η
  have hn := zero_lt_one.trans_le hN
  have hd : 0 < δ := Real.rpow_pos_of_pos hn _
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hh : H ≤ δ^7 := by
    unfold H δ roughDelta
    rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hpp : p ≤ P*δ^7 := by
    unfold p
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hp.le
  have hη : η ≤ A * δ^7 := by
    calc
      _ ≤ P*δ^7 + G * (((K*δ^7 + K*δ^7*(C+2))*L + P*δ^7 + K*δ^7*(C+2))*L + K*δ^7) := by
        unfold η
        gcongr
      _ = _ := by unfold A; ring
  refine ⟨hd,Real.rpow_pos_of_pos hn _,hh.trans ?_,mul_pos hp (Real.rpow_pos_of_pos hd _),?_,?_⟩
  · simpa using pow_le_pow_of_le_one hd.le hd1 (show 1 ≤ 7 by decide)
  · refine hη.trans ?_
    change A * δ^4 ≤ 1 at hA
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ δ^3 by positivity)]
  · rw [← ENNReal.ofReal_mul' hm]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 8 * (1024 / (δ/K)^2) * ((2+2*W)/c)^2 * (A*δ^7/δ^3) * M := by gcongr
      _ = B * δ^1 * δ := by unfold B; field_simp
      _ ≤ δ := mul_le_of_le_one_left hd.le hB
end CoulombR3.Section2

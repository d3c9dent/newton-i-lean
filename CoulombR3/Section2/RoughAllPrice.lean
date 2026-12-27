import CoulombR3.Section2.RoughWindowPrice
open Set SimpleGraph MeasureTheory Filter
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 2400000 in
theorem rough_all_price {T a K C P R A q M : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (hk : 0 < K) (hc : 0 ≤ C) (hp : 0 < P) (hr : 0 < R)
    (hA : 1 ≤ A) (hq : 0 ≤ q) (hm : 1 ≤ M) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let p := P * δ ^ (150:ℝ)
    let L := ENNReal.ofReal (A * Real.log N ^ q)
    C*((2*C*δ^3+p)+p)+p < δ*(δ-δ^3) ∧ 2*δ^3 < δ ∧
    90300 * (roughWindowPrice L T δ K R * ENNReal.ofReal M^300) +
      1200 * ((roughOrdinaryPrice L T a C p (δ^3) + ENNReal.ofReal δ) *
        ENNReal.ofReal M^300) ≤ ENNReal.ofReal (δ^(1/3:ℝ)) := by
  let B := 257 * unitBallVolumeR3 * R^2
  let J := 257 * unitBallVolumeR3 * K^2
  let X := 8 * (257 * unitBallVolumeR3) * ((2+2*C)/(14/15))^2
  let Y := 8 * (257 * unitBallVolumeR3) * ((2+2*C)/(1/3))^2
  let Z := 90300 * ((2*B+B+(T+1)*J) * M^300) +
    1200 * (((T+a)*X+(T+a)*Y+1)*M^300)
  have hb : 0 ≤ B := by unfold B; positivity [unitBallVolumeR3_nonneg]
  have hj : 0 ≤ J := by unfold J; positivity [unitBallVolumeR3_nonneg]
  have hx : 0 ≤ X := by unfold X; positivity [unitBallVolumeR3_nonneg]
  have hy : 0 ≤ Y := by unfold Y; positivity [unitBallVolumeR3_nonneg]
  have hm' := zero_le_one.trans hm
  have ha' := zero_le_one.trans hA
  have hz : 0 ≤ Z := by unfold Z; positivity
  have td : Tendsto roughDelta atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3000)
  let D := C*(2*C+2)+1
  filter_upwards [rough_case_small P 0 hp,rough_long_cost_with_logs (Z*A) 0 q 0
    (by positivity) le_rfl,(td.const_mul D).eventually (gt_mem_nhds (by norm_num : D*0 < 1/2)),
    td.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (Real.exp 1)] with N small cost hsmall hhalf hN
  intro δ p L
  obtain ⟨hd,hd1,_,_,_,hp',hpd,_⟩ := small
  have hd2 : δ^2 < 1/2 := by change δ < 1/2 at hhalf; nlinarith
  have hδ3 : 2*δ^3 < δ := by nlinarith [mul_lt_mul_of_pos_right hd2 hd]
  refine ⟨?_,hδ3,?_⟩
  · have h3 : p ≤ δ^3 := hpd.trans (pow_le_pow_of_le_one hd.le hd1 (by norm_num))
    calc
      _ ≤ C*((2*C*δ^3+δ^3)+δ^3)+δ^3 := by linarith [mul_le_mul_of_nonneg_left h3 hc]
      _ = D*δ*δ^2 := by unfold D; ring
      _ < 1/2*δ^2 := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_right hδ3 hd]
  let l := A * Real.log N ^ q
  have hl : 1 ≤ l := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hN)).mpr hN) hq)
  have hl' := zero_le_one.trans hl
  have split (x y : ℝ) (h : 0 ≤ x) : ENNReal.ofReal (l*x*y) =
      L * ENNReal.ofReal x * ENNReal.ofReal y := by
    rw [ENNReal.ofReal_mul (mul_nonneg hl' h),ENNReal.ofReal_mul hl']
  have h1 : roughWindowPrice L T δ K R ≤
      ENNReal.ofReal (l*(2*δ)*B + l*δ*B + l*(T+1)*(J*δ)) := by
    have hh : 257 * unitBallVolumeR3 * (K*δ)^2 ≤ J*δ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith : δ^2 ≤ δ) hj
    have hle := add_le_add (le_refl (L*ENNReal.ofReal (2*δ)*ENNReal.ofReal B +
      L*ENNReal.ofReal δ*ENNReal.ofReal B)) (mul_le_mul'
        (mul_le_mul' (le_refl L) (ENNReal.ofReal_le_ofReal (add_le_add (le_refl T) hd1)))
        (ENNReal.ofReal_le_ofReal hh))
    refine hle.trans ?_
    conv_rhs => rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),split _ B (by positivity),
        split _ B (by positivity),split _ (J*δ) (by positivity)]
  have h2 : roughOrdinaryPrice L T a C p (δ^3) + ENNReal.ofReal δ ≤
      ENNReal.ofReal (l*(T+a)*(X*δ) + l*(T+a)*(Y*δ) + l*δ) := by
    have hh : p/δ^3 ≤ δ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      split _ (X*δ) (by positivity),split _ (Y*δ) (by positivity)]
    exact add_le_add (add_le_add
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hx)))
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh hy))))
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hd.le hl))
  refine (add_le_add (mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl))
    (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))).trans ?_
  rw [← ENNReal.ofReal_pow hm',← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (90300 : ℝ≥0∞) = ENNReal.ofReal 90300 by norm_num,
      show (1200 : ℝ≥0∞) = ENNReal.ofReal 1200 by norm_num,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Z*A*Real.log N^q*δ := by unfold Z l; ring
    _ ≤ δ^(1/2:ℝ) := cost.1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
end CoulombR3.Section2

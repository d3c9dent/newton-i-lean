import NewtonI.Rough.Scale

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

theorem short_price {N U : ℝ} (h : Large N U) {T a K C P R A q M : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (hk : 0 < K) (hc : 0 ≤ C) (hp : 0 < P) (hr : 0 < R)
    (hA : 1 ≤ A) (hq : 0 ≤ q) (hm : 1 ≤ M) :
    K ≤ U → C ≤ U → P ≤ U → R ≤ U → M ≤ U → T ≤ U → a ≤ U →
    unitBallVolumeR3 ≤ U → A*Real.log N^q ≤ U →
    let δ := roughDelta N
    let p := P * δ ^ (150:ℝ)
    let L := ENNReal.ofReal (A * Real.log N ^ q)
    C*((2*C*δ^3+p)+p)+p < δ*(δ-δ^3) ∧ 2*δ^3 < δ ∧
    90300 * (roughWindowPrice L T δ K R * ENNReal.ofReal M^300) +
      1200 * ((roughOrdinaryPrice L T a C p (δ^3) + ENNReal.ofReal δ) *
        ENNReal.ofReal M^300) ≤ ENNReal.ofReal (δ^(1/3:ℝ)) := by
  intro ku cu pu ru mu tu au vu du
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
  have c := h.unit hc cu
  have two := h.fixed (a:=2) (by norm_num) (by norm_num)
  have one := h.fixed (a:=1) (by norm_num) (by norm_num)
  have k := h.unit hk.le ku
  have r := h.unit hr.le ru
  have t := h.unit ht tu
  have u := h.unit ha au
  have v := (h.fixed (a:=257) (by norm_num) (by norm_num)).mul (h.unit unitBallVolumeR3_nonneg vu)
  have b := v.mul (r.pow 2)
  have j := v.mul (k.pow 2)
  have m := (h.unit hm' mu).pow 300
  have w := two.add (two.mul c)
  have w₁ := w.mul (h.fixed (a:=((14:ℝ)/15)⁻¹) (by norm_num) (by norm_num))
  have w₂ := w.mul (h.fixed (a:=((1:ℝ)/3)⁻¹) (by norm_num) (by norm_num))
  rw [←div_eq_mul_inv] at w₁ w₂
  have x₀ := (h.fixed (a:=8) (by norm_num) (by norm_num)).mul v
  have price₁ := ((h.fixed (a:=90300) (by norm_num) (by norm_num))).mul
    ((((two.mul b).add b).add ((t.add one).mul j)).mul m)
  have price₂ := (h.fixed (a:=1200) (by norm_num) (by norm_num)).mul
    (((((t.add u).mul (x₀.mul (w₁.pow 2))).add
      ((t.add u).mul (x₀.mul (w₂.pow 2)))).add one).mul m)
  have hh := (price₁.add price₂).mul
    (h.unit (mul_nonneg ha' (Real.rpow_nonneg (Real.log_nonneg h.ge) _)) du)
  have rate : Z*A*Real.log N^q*roughDelta N ≤ roughDelta N^(1/2:ℝ) := by
    rw [mul_assoc Z]
    exact h.price hh (by decide)
  let D := C*(2*C+2)+1
  have hsmall : D*roughDelta N < 1/2 :=
    (h.tiny ((c.mul ((two.mul c).add two)).add one) (by decide)).trans (by norm_num)
  have small := cases_small h P 0 hp pu le_rfl h.xp.le
  have hhalf : roughDelta N < 1/2 := h.small.trans (by norm_num)
  have hN := h.sample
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
    _ ≤ δ^(1/2:ℝ) := rate
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
end
end NewtonI.Rough

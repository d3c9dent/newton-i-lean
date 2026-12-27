import NewtonI.Rough.Budget

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

theorem cases_small {N x : ℝ} (B : Large N x) (P G : ℝ) (hp : 0 < P) :
    P ≤ x → 0 ≤ G → G ≤ x →
    let δ := roughDelta N
    let H := N ^ (-(1/4:ℝ))
    let p := P * δ ^ (150:ℝ)
    0 < δ ∧ δ ≤ 1 ∧ 0 < H ∧ H ≤ δ^3 ∧ δ^3 ≤ δ ∧
    0 < p ∧ p ≤ δ^4 ∧ δ^2 ≤ 1/2 ∧ G^2 * δ^2 ≤ 1/4 ∧ G^3 * δ^2 ≤ 1/4 := by
    intro ps gs gl
    have f := B.unit gs gl
    have hN := B.ge
    have hP := (B.tiny (B.unit hp.le ps) (by decide)).le.trans (by norm_num : (1:ℝ)/4 ≤ 1)
    have h2 : roughDelta N ^ 2 < 1/2 := by nlinarith only [B.small,B.dp]
    have d : roughDelta N^2 ≤ roughDelta N := by nlinarith only [B.ds,B.dp]
    have hg := (mul_le_mul_of_nonneg_left d (f.pow 2).nonneg).trans_lt
      (B.tiny (f.pow 2) (by decide))
    have hg' := (mul_le_mul_of_nonneg_left d (f.pow 3).nonneg).trans_lt
      (B.tiny (f.pow 3) (by decide))
    intro δ H p
    have hn := zero_lt_one.trans_le hN
    have hd : 0 < δ := Real.rpow_pos_of_pos hn _
    have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
    refine ⟨hd,hd1,Real.rpow_pos_of_pos hn _,?_,?_,mul_pos hp (Real.rpow_pos_of_pos hd _),?_,
      h2.le,hg.le,hg'.le⟩
    · unfold H δ roughDelta
      rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    · simpa using pow_le_pow_of_le_one hd.le hd1 (show 1 ≤ 3 by decide)
    · have hh : δ^(150:ℝ) ≤ δ^5 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
      change P*δ ≤ 1 at hP
      exact (mul_le_mul_of_nonneg_left hh hp.le).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤ δ^4 by positivity)])

theorem rotate_scale {N x : ℝ} (J : Large N x) {K P W C L G c M : ℝ}
    (hk : 0 < K) (hp : 0 < P) (hw : 0 ≤ W) (hc : 0 ≤ C)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (hcoef : 0 < c) (hm : 0 ≤ M) :
    K ≤ x → P ≤ x → W ≤ x^15 → C ≤ x → L ≤ x → G ≤ x → 1/3 ≤ c → M ≤ x →
    let δ := roughDelta N
    let H := N ^ (-(1/4:ℝ))
    let p := P * δ ^ (150:ℝ)
    let η := p + G * (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    0 < δ ∧ 0 < H ∧ H ≤ δ ∧ 0 < p ∧ η ≤ δ^3 ∧
    ENNReal.ofReal (8 * (1024 / (δ/K)^2) * ((2+2*W)/c)^2 * (η/δ^3)) *
      ENNReal.ofReal M ≤ ENNReal.ofReal δ := by
  intro kx px wx cx lx gx cc mx
  let A := P + G * (((K + K*(C+2))*L + P + K*(C+2))*L + K)
  let B := 8 * 1024 * K^2 * ((2+2*W)/c)^2 * A * M
  have k := J.unit hk.le kx
  have v := J.unit hp.le px
  have w : Cost x 15 W := ⟨hw,wx,J.two⟩
  have two := J.fixed (a:=2) (by norm_num) (by norm_num)
  have l := J.unit hl lx
  have g := J.unit hg gx
  have f := k.mul ((J.unit hc cx).add two)
  have core := ((((k.add f).mul l).add v).add f).mul l
  have aa := v.add (g.mul (core.add k))
  have c' := J.fixed (a:=3) (by norm_num) (by norm_num)
  have ratio : Cost x 20 ((2+2*W)/c) := by
    have z := (two.add (two.mul w)).mul c'
    have d : (2+2*W)/c ≤ (2+2*W)*3 := by
      rw [div_le_iff₀ hcoef,mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    exact ⟨by positivity,d.trans (z.up (by decide : 1+(1+15)+1+1 ≤ 20)).bound, J.two⟩
  have b₀ := (J.fixed (a:=8*1024) (by norm_num) (by norm_num)).mul (k.pow 2)
  have b₁ := ((b₀.mul (ratio.pow 2)).mul aa).mul (J.unit hm mx)
  have hN := J.ge
  have hA : A * roughDelta N^4 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one J.dp.le J.ds (by decide : (4:ℕ) ≠ 0))
      aa.nonneg).trans ((J.tiny aa (by decide)).le.trans (by norm_num))
  have hB : B * roughDelta N^1 ≤ 1 := by
    rw [pow_one]
    exact (J.tiny b₁ (by decide)).le.trans (by norm_num)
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
end
end NewtonI.Rough

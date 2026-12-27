import NewtonI.Predict.Budget

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}
namespace Hard
variable (L : Hard P bg e t)
include L
lemma pQ : P.G.p e * P.G.Q e ≤ slack bg A * P.N ^ (-(17:ℝ)/20) := by
  have hw := L.heavy
  let U := P.uniform L.stop L.iso
  have hp := P.G.pp e
  have hQ := P.G.QQ e
  have hN := P.nn
  have hNpath : (P.G.path e).N = P.N := rfl
  have hcap : P.G.w e ≤
      41 * P.C ^ 6 * (P.N⁻¹ / (P.G.p e ^ 2 * P.G.Q e ^ 2)) := by
    simpa [Pulse.amp, Pulse.m, Pulse.N, hNpath] using U.weight_cap
  have hpQ : P.G.p e * P.G.Q e ≤
      Real.sqrt 41 * P.C ^ 3 * P.N ^ (-(17 : ℝ) / 20) := by
    have hsq : (P.G.p e * P.G.Q e) ^ 2 ≤
        41 * P.C ^ 6 * P.N ^ (-(17 : ℝ) / 10) := by
      have hmul : P.G.w e * (P.G.p e * P.G.Q e) ^ 2 ≤
          41 * P.C ^ 6 * P.N⁻¹ := by
        have := mul_le_mul_of_nonneg_right hcap (sq_nonneg (P.G.p e * P.G.Q e))
        refine this.trans_eq ?_
        field_simp [hp.ne', hQ.ne']
      have hlow : P.N ^ (7 / 10 : ℝ) * (P.G.p e * P.G.Q e) ^ 2 ≤
          41 * P.C ^ 6 * P.N⁻¹ :=
        (mul_le_mul_of_nonneg_right hw.le (sq_nonneg _)).trans hmul
      have hpow : 0 < P.N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
      have hdiv : (P.G.p e * P.G.Q e) ^ 2 ≤
          (41 * P.C ^ 6 * P.N⁻¹) / P.N ^ (7 / 10 : ℝ) :=
        (le_div_iff₀' hpow).2 hlow
      refine hdiv.trans_eq ?_
      have hinv : (P.N ^ (7 / 10 : ℝ))⁻¹ = P.N ^ (-(7 : ℝ) / 10) := by
        rw [← Real.rpow_neg hN.le]
        ring_nf
      have hprod : P.N⁻¹ * P.N ^ (-(7 : ℝ) / 10) = P.N ^ (-(17 : ℝ) / 10) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
        ring_nf
      rw [div_eq_mul_inv, hinv, mul_assoc, hprod]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg hp.le hQ.le)] at hsqrt
    refine hsqrt.trans_eq ?_
    have hC : 0 ≤ P.C := by linarith [P.large]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 41)]
    have hC6 : Real.sqrt (P.C ^ 6) = P.C ^ 3 := by
      rw [show P.C ^ 6 = (P.C ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hC _)]
    have hroot : Real.sqrt (P.N ^ (-(17 : ℝ) / 10)) =
        P.N ^ (-(17 : ℝ) / 20) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      ring_nf
    rw [hC6, hroot]
  refine hpQ.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg P.nn.le _))
  exact (Local.Edges.common_le P.unit_C (by decide)
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)).trans L.K

lemma invQ : (P.G.Q e)⁻¹ ≤ slack bg A ^ 2 * P.N ^ ((3:ℝ)/20) := by
  have hp := P.G.pp e
  have hq := P.G.QQ e
  have hn := P.nn
  have v := L.toBudget.wp
  calc
    _ = P.N * (P.G.p e * P.G.Q e) * P.G.θ e := by
      unfold Local.Edges.θ
      change _ = P.N * _ * (P.N * P.G.p e * P.G.Q e ^ 2)⁻¹
      field_simp
    _ ≤ P.N * (slack bg A * P.N ^ (-(17:ℝ)/20)) * slack bg A := by
      have ht := P.G.θ_pos e
      exact mul_le_mul (mul_le_mul_of_nonneg_left L.pQ hn.le) (L.theta.trans L.small) ht.le
        (by positivity)
    _ = _ := by
      rw [show (3:ℝ)/20 = 1 + (-(17:ℝ)/20) by norm_num,Real.rpow_add hn, Real.rpow_one]
      ring

lemma pericentre : P.G.p e ≤ slack bg A ^ 3 * P.N ^ (-(7:ℝ)/10) := by
  have hp := P.G.pp e
  have hq := P.G.QQ e
  have hn := P.nn
  have v := L.toBudget.wp
  calc
    _ = P.G.p e * P.G.Q e * (P.G.Q e)⁻¹ := by field_simp
    _ ≤ slack bg A * P.N ^ (-(17:ℝ)/20) *
        (slack bg A ^ 2 * P.N ^ ((3:ℝ)/20)) :=
      mul_le_mul L.pQ L.invQ (by positivity) (by positivity)
    _ = _ := by
      rw [show -(7:ℝ)/10 = -(17:ℝ)/20 + (3:ℝ)/20 by norm_num,Real.rpow_add hn]
      ring

lemma h : P.G.h e ≤ slack bg A ^ 5 * P.N ^ (-(11:ℝ)/20) := by
  have hq := P.G.QQ e
  have hn := P.nn
  have v := L.toBudget.wp
  rw [Local.Edges.h, div_eq_mul_inv]
  refine (mul_le_mul L.pericentre L.invQ (by positivity) (by positivity)).trans_eq ?_
  rw [show -(11:ℝ)/20 = -(7:ℝ)/10 + (3:ℝ)/20 by norm_num,Real.rpow_add hn]
  ring

lemma scale : 100 * slack bg A ^ 2 * P.G.h e ≤ width P.N := by
  have w := L.toBudget.wp
  have b := L.big
  have n := P.nn
  calc
    _ ≤ slack bg A * slack bg A ^ 2 * (slack bg A ^ 5 * P.N ^ (-(11:ℝ)/20)) := by
      have hr := P.G.hh e
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [b]) (sq_nonneg _)) L.h
        hr.le (by positivity)
    _ = slack bg A ^ 8 * P.N ^ (-(11:ℝ)/20) := by ring
    _ ≤ _ := L.toBudget.absorb (by decide) (by norm_num)

lemma short : P.G.p e < A.T * P.G.Q e / 2 := by
  have hq := P.G.QQ e
  have hw := P.G.hh e
  have v : 2*P.G.h e*bg.T⁻¹ < 1 := by
    have q : 2 * bg.T⁻¹ < 100 * slack bg A ^ 2 := by nlinarith only [L.span,L.big]
    exact (show 2 * P.G.h e * bg.T⁻¹ < 100 * slack bg A ^ 2 * P.G.h e by
      linarith only [mul_lt_mul_of_pos_right q hw]).trans_le (L.scale.trans L.toBudget.width_small)
  rw [←div_eq_mul_inv,div_lt_one bg.hT,Local.Edges.h,←mul_div_assoc,div_lt_iff₀ hq] at v
  rw [L.duration]
  linarith only [v]

lemma small_centre : |max t 0 - P.G.τ e| ≤ width P.N/2 := by
  have a : 2 * slack bg A ≤ 100 * slack bg A ^ 2 := by nlinarith only [L.big]
  linarith only [L.centre,L.scale,mul_le_mul_of_nonneg_right a (P.G.hh e).le]

lemma Qinv : (P.G.Q e)⁻¹ ≤ P.N ^ ((1:ℝ)/6) :=
  L.invQ.trans (L.toBudget.absorb (by decide) (by norm_num))

end Hard

end
end NewtonI.Predict


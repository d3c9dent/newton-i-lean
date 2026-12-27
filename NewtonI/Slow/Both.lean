import NewtonI.Slow.March

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q M a b c K B d : ℝ}

open scoped Interval
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Moment

def price (M B J : ℝ) := 7*ceiling M B*Real.exp (2*J)
namespace Cost
variable (L : Cost a b M B J) (p : March L X V F E)
include L p

lemma integrated :
    (∫ u in a..b, F u) ≤ 2*ceiling M B*Real.exp (2*J)*E := by
  have hD := ceiling_one L.mass L.moment
  have e := p.seed
  have i : IntervalIntegrable L.W volume a b := L.w_con.intervalIntegrable_of_Icc L.order
  let K := ceiling M B*(2*E*Real.exp J)
  have k : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∫ u in a..b, K * L.W u := by
      apply intervalIntegral.integral_mono_on L.order p.intF (i.const_mul _)
      intro u hu
      apply (p.forcing _ hu).trans
      rw [L.restore X u]
      unfold W K
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (show L.G u ≤ _ from gain_cap L.mass L.moment L.z L.c L.d u)
        (L.normalized p hu) (L.y_pos p hu)
        (mul_nonneg (zero_le_one.trans hD) (toll_nn L.mass L.moment ..))) (L.nn _ hu))
      exact le_of_eq (by ring)
    _ = K*(∫ u in a..b, L.W u) := intervalIntegral.integral_const_mul K L.W
    _ ≤ K*Real.exp J := mul_le_mul_of_nonneg_left
      (L.bill.trans (by linarith [Real.add_one_le_exp J])) k
    _ = _ := by rw [two_mul J,Real.exp_add]; unfold K; ring

theorem endpoint : X b + V b ≤ price M B J*E := by
  have hb : b ∈ Icc a b := ⟨L.order,le_rfl⟩
  have h₀ := p.seed
  have c := ceiling_one L.mass L.moment
  have g := Real.one_le_exp (by linarith [L.pay] : 0 ≤ 2*J)
  have h : E ≤ ceiling M B * Real.exp (2*J)*E :=
    le_mul_of_one_le_left h₀ (one_le_mul_of_one_le_of_one_le c g)
  have x : (∫ u in a..b, (b-u)*F u) ≤ ∫ u in a..b, F u :=
    intervalIntegral.integral_mono_on L.order (p.intF.continuousOn_mul (by fun_prop)) p.intF
      fun u hu => mul_le_of_le_one_left (p.nn _ hu) (by linarith [hu.1,L.short])
  unfold price
  linarith only [x,h,L.duhamel p hb,p.velocity b hb,L.integrated p]

def reverse (L : Cost a b M B J) : Cost a b M B J where
  c := reflect a b L.c
  d := reflect a b L.d
  z := reflect a b L.z
  f t := L.f (reflect a b t)
  order := L.order
  short := L.short
  mass := L.mass
  moment := L.moment
  cont := L.cont.comp (show ContinuousOn (reflect a b) (Icc a b) by unfold reflect; fun_prop)
    (fun _ => Moment.back)
  nn _ ht := L.nn _ (Moment.back ht)
  bill := by
    have h := reflect_eq L.W a b b
    rw [show reflect a b b = a by unfold reflect; ring] at h
    refine le_trans (le_of_eq (Eq.trans (intervalIntegral.integral_congr ?_) h)) L.bill
    intro t ht
    have e (p : ℝ) : |t - reflect a b p| = |reflect a b t - p| := by
      rw [show t - reflect a b p = -(reflect a b t - p) by unfold reflect; ring,abs_neg]
    simp only [W,toll,rad,e]
end Cost

end
end NewtonI.Slow

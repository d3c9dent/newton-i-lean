import NewtonI.Descent.Grid

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}

/-- The first moment of the acceleration coefficient, in physical units. -/
def slope (H : ℝ) (P : Arc) (v : ℝ) := H + 32*P.moment v
def fee (H θ : ℝ) := H + 32*3456002*(1+max 0 (Real.log θ))

lemma slope_nn (P : Arc) (hH : 0 ≤ K) (v) : 0 ≤ slope K P v := by
  have := P.D_nonneg v
  unfold slope Arc.moment
  positivity

lemma slope_cont (P : Arc) (K : ℝ) : ContinuousOn (slope K P) (Icc 0 P.τ) :=
  continuousOn_const.add (continuousOn_const.mul
    (P.cmoment.mono (Icc_subset_Icc_right P.nearest.2)))

lemma slope_fee (P : Arc) (hH : 0 ≤ K) :
    (∫ v in (0:ℝ)..P.τ, slope K P v) ≤ fee K P.θ := by
  have hi : IntervalIntegrable P.moment volume 0 P.s :=
    P.cmoment.intervalIntegrable_of_Icc P.orbit.time
  have hj : IntervalIntegrable P.moment volume 0 P.τ :=
    (P.cmoment.mono (Icc_subset_Icc_right P.nearest.2)).intervalIntegrable_of_Icc P.nearest.1
  have l : (∫ v in (0:ℝ)..P.τ, P.moment v) ≤ (∫ v in (0:ℝ)..P.s, P.moment v) :=
    intervalIntegral.integral_mono_interval le_rfl P.nearest.1 P.nearest.2
      (Eventually.of_forall fun v => mul_nonneg (abs_nonneg _) (P.D_nonneg v)) hi
  have y : (∫ v in (0:ℝ)..P.s, P.moment v) ≤
      3456002 * (1 + max 0 (Real.log P.θ)) :=
    P.pmoment.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  unfold slope fee
  rw [intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
  linarith only [l,y,mul_le_of_le_one_left hH (P.nearest.2.trans P.one)]

lemma slope_dom (P : Arc) (hH : 0 ≤ K) (ht : t ∈ Icc 0 P.τ) :
    (P.τ-t)*(K + 32*P.D t) ≤ slope K P t := by
  have lp := P.nearest.2.trans P.one
  rw [slope, Arc.moment,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith only [mul_le_of_le_one_left hH (show P.τ - t ≤ 1 by linarith [ht.1])]
end
end NewtonI.Early

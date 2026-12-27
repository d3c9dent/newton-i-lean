import NewtonI.Early.Scale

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
open Descent
def exponent (bg : Background) (err : ℝ) :=
  3/50 - lamStar bg - (32*3456002+1)*df bg err

lemma exponent_pos (bg : Background) (h : 0 < err) : 0 < exponent bg err := by
  have hlam := lamStar_small bg
  norm_num at hlam
  have hκ : kappa bg err ≤ chiMin bg := by
    have r := kappa_chi bg h
    have hp : 1 ≤ (Settings.power bg.p : ℝ) := by
      exact_mod_cast (show 1 ≤ Settings.power bg.p by unfold Settings.power; omega)
    linarith only [r,le_mul_of_one_le_right (kappa_pos bg h).le hp, kappa_pos bg h]
  have c := (df_le_kappa bg h).trans hκ
  unfold chiMin nu at c
  unfold exponent
  unfold lamStar at *
  linarith only [c,hlam]

lemma clearance (hn : 1 < N) (hdf : 0 < d) (hq : 0 < q)
    (upper : q ≤ 2*N^(-(7:ℝ)/25))
    (pay : 32*Real.exp (K+32*3456002) < N^(3/50-a-(32*3456002+1)*d)) :
    N^(-(1/2:ℝ)+a) * Real.exp (fee K (N^d)) < distance N⁻¹ q (N^d) / 8 := by
  have hp := zero_lt_one.trans hn
  have E : Real.exp (fee K (N^d)) = Real.exp (K+32*3456002)*N^(32*3456002*d) := by
    rw [fee,Real.log_rpow hp,max_eq_right (mul_nonneg hdf.le (Real.log_nonneg hn.le)),
      Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1
    ring
  rw [E,distance,lt_div_iff₀ (by norm_num),lt_div_iff₀ (by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le upper 2)
      (by positivity : 0 ≤ N^d)) (by positivity))
  have z := mul_lt_mul_of_pos_right pay (by positivity :
    0 < N^(-(1/2:ℝ)+a) * N^(32*3456002*d) * (N^(-(7:ℝ)/25))^2 * N^d)
  apply lt_of_eq_of_lt _ (z.trans_eq ?_)
  · ring
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_neg_one]
  congr 1
  push_cast
  ring

def Paid (bg : Background) (err N : ℝ) :=
  ∀ q : ℝ, 0 < q → q ≤ 2*N^(-(7:ℝ)/25) →
    N^(-(1/2:ℝ)+lamStar bg) * Real.exp (fee bg.L0 (N^(df bg err))) <
      distance N⁻¹ q (N^(df bg err)) / 8

lemma paid_eventual (bg : Background) (h : 0 < err) :
    ∀ᶠ n : ℕ in atTop, Paid bg err n := by
  apply tendsto_natCast_atTop_atTop.eventually
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (exponent_pos bg h)).eventually
      (eventually_gt_atTop (32 * Real.exp (bg.L0+32*3456002)))] with N hn p q hq u
  exact clearance hn (df_pos bg h) hq u p
end
end NewtonI.Early


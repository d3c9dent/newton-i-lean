import NewtonI.Descent.Charge

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Finset
variable {X : Type} [Fintype X] [DecidableEq X]
  {I : NewtonBackground} {bg : Background} {C₀ r : ℝ} {w : X → Band}
variable {n : ℕ}

def bill (I : NewtonBackground) (bg : Background) (C₀ r : ℝ) (n : ℕ) :=
  ∑ S ∈ (univ : Finset (Edge n)).powerset,
    ∑ w ∈ (Fintype.piFinset (fun _ : S => bands n r)).filter (heavy n r),
      ∑ _k ∈ sizes bg n C₀ w, cost I bg n C₀ w

theorem weighted (I : NewtonBackground) (bg : Background) (hn : 0 < (n:ℝ)) (l : 1 ≤ Real.log n)
    (hc : 2 ≤ C₀) (r : ℝ) :
    ENNReal.ofReal ((n:ℝ)^(r/2)) * bill I bg C₀ r n ≤
      2 * ENNReal.ofReal (Real.exp (9 * Real.log n * charge I bg C₀)) := by
  unfold bill
  rw [Finset.mul_sum]
  apply (sum_le_sum (fun (S : Finset (Edge n)) _ => band_sum (X:=↥S) I bg hn hc r)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  have pos := charge_pos I bg hc
  apply le_trans _ (ENNReal.ofReal_le_ofReal (count_exp hn l pos.le r))
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro S _
  apply sum_nonneg
  intro w _
  apply Finset.prod_nonneg
  intro i _
  unfold rate
  positivity

def threshold (I : NewtonBackground) (bg : Background) (r : ℝ) :=
  max 2 (36 * I.Cf^2 * price bg / r)

lemma threshold_le (I : NewtonBackground) (bg : Background) (r : ℝ) :
    2 ≤ threshold I bg r := le_max_left _ _

lemma cut_small (hr : 0 < r) (hc : threshold I bg r ≤ C₀) :
    9 * charge I bg C₀ ≤ r/4 := by
  have c : 0 < C₀ := lt_of_lt_of_le (by norm_num) ((threshold_le I bg r).trans hc)
  have low := (div_le_iff₀ hr).mp ((le_max_right _ _).trans hc)
  rw [charge,← mul_div_assoc,div_le_iff₀ c]
  linarith only [low]

lemma bill_bound (hn : 0 < (n:ℝ)) (l : 1 ≤ Real.log n)
    (hr : 0 < r) (hc : threshold I bg r ≤ C₀) :
    bill I bg C₀ r n ≤ 2 * ENNReal.ofReal ((n:ℝ)^(-r/4)) := by
  have a := weighted I bg hn l ((threshold_le I bg r).trans hc) r
  have p := Real.rpow_pos_of_pos hn (r/2)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top).mp
  apply a.trans
  rw [mul_left_comm,← ENNReal.ofReal_mul p.le,← Real.rpow_add hn]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos hn, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (cut_small hr hc) (show 0 ≤ Real.log n by linarith)]

end
end NewtonI.Descent


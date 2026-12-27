import NewtonI.Descent.Extract
import NewtonI.Descent.Counting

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

def charge (I : NewtonBackground) (bg : Background) (C₀ : ℝ) := I.Cf^2 * price bg / C₀

lemma charge_pos (I : NewtonBackground) (bg : Background) (hc : 2 ≤ C₀) :
    0 < charge I bg C₀ := div_pos (mul_pos (pow_pos I.hCf _) (price_pos bg)) (by linarith)

lemma unit_bound (I : NewtonBackground) (bg : Background) (hn : 0 < N) (hc : 2 ≤ C₀)
    (v : Band) :
    ENNReal.ofReal (tilt v) * (cap I ^ 2 * ((⌊wheels bg N C₀ v⌋₊:ℝ≥0∞) *
      volume (tile bg N⁻¹ (speed v) (depth C₀ v)))) ≤
      ENNReal.ofReal (rate (charge I bg C₀ * N⁻¹^2) v) := by
  have hd := depth_large hc v
  have bound := deep_cost bg (inv_pos.mpr hn) (speed_pos v) hd rfl
  apply (mul_le_mul_right (mul_le_mul_right bound (cap I ^ 2)) (ENNReal.ofReal (tilt v))).trans
  rw [cap,← ENNReal.ofReal_pow I.hCf.le,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (tilt_pos v).le]
  exact le_of_eq (congrArg ENNReal.ofReal (by
    rw [← mul_div_assoc,tilt_div,charge]
    congr 1
    ring))

def cost (I : NewtonBackground) (bg : Background) (N C₀ : ℝ) (w : X → Band) : ℝ≥0∞ :=
  cap I ^ (2*Fintype.card X) *
    (2 * ∏ e, volume (tile bg N⁻¹ (speed (w e)) (depth C₀ (w e))))

lemma clock_sum (I : NewtonBackground) (bg : Background)
    (hn : 0 < N) (hc : 2 ≤ C₀) (h : heavy N r w) :
    ENNReal.ofReal (N^(r/2)) * (∑ _k ∈ sizes bg N C₀ w, cost I bg N C₀ w) ≤
      2 * ENNReal.ofReal (∏ e, rate (charge I bg C₀ * N⁻¹^2) (w e)) := by
  have wt := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => (tilt_pos (w e)).le)] at wt
  have rateN (i : X) : 0 ≤ rate (charge I bg C₀ * N⁻¹^2) (w i) := by
    have t := charge_pos I bg hc
    unfold rate
    positivity
  apply (mul_le_mul_left wt _).trans
  rw [sum_const,nsmul_eq_mul,sizes,Fintype.card_piFinset]
  simp only [card_range,Nat.cast_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => rateN i)]
  apply le_trans _ (mul_le_mul_right (Finset.prod_le_prod
    (s:=univ) (fun i _ => unit_bound I bg hn hc (w i))) 2)
  rw [cost,pow_mul]
  simp only [prod_mul_distrib,prod_const,card_univ]
  exact le_of_eq (by ac_rfl)

lemma band_sum (I : NewtonBackground) (bg : Background)
    (hn : 0 < N) (hc : 2 ≤ C₀) (r : ℝ) :
    ENNReal.ofReal (N^(r/2)) *
      (∑ w ∈ (Fintype.piFinset (fun _ : X => bands N r)).filter (heavy N r),
        ∑ _k ∈ sizes bg N C₀ w, cost I bg N C₀ w) ≤
      2 * ENNReal.ofReal (∑ w ∈ Fintype.piFinset (fun _ : X => bands N r),
        ∏ i, rate (charge I bg C₀ * N⁻¹^2) (w i)) := by
  rw [Finset.mul_sum]
  apply (sum_le_sum (fun w m => clock_sum I bg hn hc (mem_filter.mp m).2)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  have nn : ∀ w : X → Band, 0 ≤ ∏ i, rate (charge I bg C₀ * N⁻¹^2) (w i) := by
    intro w
    have t := charge_pos I bg hc
    apply Finset.prod_nonneg
    intro i _
    unfold rate
    positivity
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => nn w)]
  exact sum_le_sum_of_subset (filter_subset _ _)

end
end NewtonI.Descent


-- Adapted from CoulombR3/Section3/SpreadToll.lean for Newton-I §8.7.
import NewtonI.Spread.Ratio
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open TreeVolume
variable {B : Coarse.Kit} [Short B] {L : RoughSpatialField}
  {data : RoughFieldData B.Tbar B.T}
  {T R a A d b C r u s D₁ p q t W U Q : ℝ} {z : PhasePoint} {j : RoughPin} {K : ℝ≥0∞}

variable {E X : ℝ} {Z Z' : PhasePoint}

variable {H Y F D₂ m : ℝ} {i : PairBin N} {price : ℝ≥0∞}


lemma large_charge (one : 1 ≤ N) (h : Risk N U) (qp : 0 < q) (pp : 0 < p)
    (l : N^(-(1/3:ℝ)) ≤ 2*q) (w : 1 ≤ Y) (f : 1 ≤ F) (g : 1 ≤ H)
    (dp : 0 < d) (mp : 0 < m) (k : m⁻¹ ≤ F*Y*d) (R : ℝ) :
    (m⁻¹*N⁻¹)*(H/(p^3*q)) ≤ charge H R F Y U d * (p^3*(q+U))⁻¹ := by
  have np := zero_lt_one.trans_le one
  have up := h.pos np
  have hp := zero_lt_one.trans_le g
  have fp := zero_lt_one.trans_le f
  have yp := zero_lt_one.trans_le w
  have b := ratio one h qp l
  calc
    _ = m⁻¹ * H * (N⁻¹*((q+U)/q)) * (p^3*(q+U))⁻¹ := by field_simp
    _ ≤ F*Y*d*H*(3*U^2)*(p^3*(q+U))⁻¹ := by gcongr
    _ = (3*H*F)*Y*U^2*d*(p^3*(q+U))⁻¹ := by ring
    _ ≤ _ := by
      have a : 3*H*F ≤ postage H R F := le_add_of_nonneg_right (by positivity)
      unfold charge
      gcongr

lemma small_charge (up : 0 < U) (dp : 0 < d) (ds : d ≤ 2)
    (w : 1 ≤ Y) (f : 1 ≤ F) (g : 1 ≤ H) (b : 0 < q) (t : q ≤ tall R + 1) :
    4*(d*U*q)^2 ≤ charge H R F Y U d := by
  have hp := zero_lt_one.trans_le g
  have fp := zero_lt_one.trans_le f
  have e : 8*(tall R + 1)^2 ≤ postage H R F := le_add_of_nonneg_left (by positivity)
  calc
    4*(d*U*q)^2 = 4*q^2 * d * U^2 * d := by ring
    _ ≤ 4*(tall R + 1)^2 * 2 * U^2 * d := by gcongr
    _ = 8*(tall R + 1)^2 * U^2 * d := by ring
    _ ≤ _ := by
      have y := e.trans (le_mul_of_one_le_right (postage_pos g f _).le w)
      unfold charge
      gcongr

lemma sustained (ap : 0 < a) (bp : 0 < b) (f : ℝ → ℝ≥0∞)
    (e : ∃ t, ∀ x ∈ Icc t (t+a/(4*b)), f x = ENNReal.ofReal ((a^3*b)⁻¹)) :
    1 ≤ ENNReal.ofReal (4*(a*b)^2) * ∫⁻ t, f t := by
  obtain ⟨t,h⟩ := e
  let I := Icc t (t+a/(4*b))
  have m : MeasurableSet I := measurableSet_Icc
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_mono
    (show I.indicator (fun _ => ENNReal.ofReal ((a^3*b)⁻¹)) ≤ f from ?_)))
  · rw [lintegral_indicator_const m]
    unfold I
    rw [Real.volume_Icc,add_sub_cancel_left,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),show 4*(a*b)^2 * ((a^3*b)⁻¹ * (a/(4*b))) = 1 by
        field_simp, ENNReal.ofReal_one]
  intro x
  by_cases r : x ∈ I
  · rw [indicator_of_mem r,h _ r]
  rw [indicator_of_notMem r]
  exact bot_le

end
end NewtonI.Spread

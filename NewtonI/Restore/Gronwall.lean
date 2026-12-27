import NewtonI.Restore.Delivery
import CoulombR3.Section3.RestoreTravelBound

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
variable (P Q)
def bgDiff (i : Fin A.n) (t : ℝ) := P.P.E i t - Q.P.E i t
lemma bg_c (i : Fin A.n) : ContinuousOn (bgDiff P Q i) (P.commonSet Q) :=
  ((P.P.cE i).mono (P.common_left Q)).sub ((Q.P.cE i).mono (P.common_right Q))
lemma X_c (i : Fin A.n) : ContinuousOn (X P Q i) (P.commonSet Q) :=
  ((P.P.cX i).mono (P.common_left Q)).sub ((Q.P.cX i).mono (P.common_right Q))
lemma V_c (i : Fin A.n) : ContinuousOn (V P Q i) (P.commonSet Q) :=
  ((P.P.cV i).mono (P.common_left Q)).sub ((Q.P.cV i).mono (P.common_right Q))
lemma phase_c (i : Fin A.n) : ContinuousOn (phase P Q i) (P.commonSet Q) :=
  (X_c P Q i).norm.add (V_c P Q i).norm
lemma phase_nn (i : Fin A.n) (t : ℝ) : 0 ≤ phase P Q i t :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)
lemma move (i : Fin A.n) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    X P Q i t-X P Q i s = ∫ u in s..t, V P Q i u := by
  have a := uIcc_subset_Icc hs ht
  refine (Linear.segment_ftc (x:=X P Q i) ?_ ((V_c P Q i).mono a)).symm
  intro u hu
  exact ((P.P.regular.dx (P.common_left Q (a hu)) i).sub
    (Q.P.regular.dx (P.common_right Q (a hu)) i)).hasDerivWithinAt

lemma dev_inc (P : Trial A) (i : Fin A.n) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    dev P i t-dev P i s = (P.P.V i t - P.P.V i s) - ∫ u in s..t, P.P.E i u := by
  rw [dev,dev,← intervalIntegral.integral_add_adjacent_intervals
    ((P.P.cE i).mono (uIcc_subset_Icc P.P.zero hs)).intervalIntegrable
    ((P.P.cE i).mono (uIcc_subset_Icc hs ht)).intervalIntegrable]
  abel
lemma velocity_inc (i : Fin A.n) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    V P Q i t - V P Q i s - (∫ u in s..t, bgDiff P Q i u) = delta P Q i t - delta P Q i s := by
  rw [delta,delta,sub_sub_sub_comm (dev P i t),dev_inc _ _ (P.common_left Q hs) (P.common_left Q ht),
    dev_inc _ _ (P.common_right Q hs) (P.common_right Q ht)]
  unfold V bgDiff
  rw [intervalIntegral.integral_sub
    ((P.P.cE i).mono ((uIcc_subset_Icc hs ht).trans (P.common_left Q))).intervalIntegrable
    ((Q.P.cE i).mono ((uIcc_subset_Icc hs ht).trans (P.common_right Q))).intervalIntegrable]
  abel

variable {P Q}
def rate (A : Cover.Family) := 1+A.H
lemma rate_nn (A : Cover.Family) : 0 ≤ rate A := add_nonneg zero_le_one A.field.nn

theorem transfer (p : 0 ≤ D) (h : Residual P Q H D) (x : H.verts)
    (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    phase P Q x t ≤ Real.exp (rate A* |t-s|)*(phase P Q x s + 2*D) := by
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn A)
    (add_nonneg (phase_nn P Q x s) (by positivity)) (phase_c P Q x) ?_ t ht
  intro u hu
  have arc := ((uIoc_subset_uIcc (a:=s) (b:=u)).trans (uIcc_subset_Icc hs hu))
  have j := ((bg_c P Q x).norm.integrableOn_Icc (μ:=volume)).mono_set arc
  have k := ((V_c P Q x).norm.integrableOn_Icc (μ:=volume)).mono_set arc
  have v := ((phase_c P Q x).integrableOn_Icc (μ:=volume)).mono_set arc
  have y : (∫ r in Set.uIoc s u, ‖V P Q x r‖) + (∫ r in Set.uIoc s u, ‖bgDiff P Q x r‖) ≤
      ∫ r in Set.uIoc s u, rate A * phase P Q x r := by
    rw [← integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have l : ‖bgDiff P Q x r‖ ≤ A.H*‖X P Q x r‖ :=
      Tube.field_lip A.field (P.P.full (P.common_left Q (arc hr))) _ _
    change ‖V P Q x r‖ + _ ≤ (1+A.H)*(‖X P Q x r‖ + ‖V P Q x r‖)
    linarith only [l,norm_nonneg (X P Q x r),mul_nonneg A.field.nn (norm_nonneg (V P Q x r))]
  have m : ‖X P Q x u-X P Q x s‖ ≤ ∫ r in Set.uIoc s u, ‖V P Q x r‖ := by
    rw [move P Q _ hs hu]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have e : ‖V P Q x u - V P Q x s - (∫ r in s..u, bgDiff P Q x r)‖ ≤ D+D := by
    rw [velocity_inc P Q _ hs hu]
    exact (norm_sub_le _ _).trans (add_le_add (h x _ hu) (h x _ hs))
  have b := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  change ‖X P Q x u‖ + ‖V P Q x u‖ ≤ ‖X P Q x s‖ + ‖V P Q x s‖ + 2*D + _
  linarith only [m,b,y,norm_le_norm_sub_add (X P Q x u) (X P Q x s),
    norm_le_norm_sub_add (V P Q x u) (V P Q x s)]

end
end NewtonI.Restore

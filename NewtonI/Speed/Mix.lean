import NewtonI.Restore.Gronwall
import CoulombR3.Section3.RestoreTravelBound

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Speed.PairFlow
open NewtonI.Restore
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
def X (i j : Fin A.n) (t : ℝ) := P.P.X i t - Q.P.X j t
def V (i j : Fin A.n) (t : ℝ) := P.P.V i t - Q.P.V j t
def phase (i j : Fin A.n) (t : ℝ) := ‖X P Q i j t‖ + ‖V P Q i j t‖
def delta (i j : Fin A.n) (t : ℝ) := dev P i t - dev Q j t
def bgDiff (i j : Fin A.n) (t : ℝ) := P.P.E i t - Q.P.E j t
lemma bg_c (i j : Fin A.n) : ContinuousOn (bgDiff P Q i j) (P.commonSet Q) :=
  ((P.P.cE i).mono (P.common_left Q)).sub ((Q.P.cE j).mono (P.common_right Q))
lemma X_c (i j : Fin A.n) : ContinuousOn (X P Q i j) (P.commonSet Q) :=
  ((P.P.cX i).mono (P.common_left Q)).sub ((Q.P.cX j).mono (P.common_right Q))
lemma V_c (i j : Fin A.n) : ContinuousOn (V P Q i j) (P.commonSet Q) :=
  ((P.P.cV i).mono (P.common_left Q)).sub ((Q.P.cV j).mono (P.common_right Q))
lemma phase_c (i j : Fin A.n) : ContinuousOn (phase P Q i j) (P.commonSet Q) :=
  (X_c P Q i j).norm.add (V_c P Q i j).norm
lemma phase_nn (i j : Fin A.n) (t : ℝ) : 0 ≤ phase P Q i j t :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)
lemma move (i j : Fin A.n) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    X P Q i j t-X P Q i j s = ∫ u in s..t, V P Q i j u := by
  have a := uIcc_subset_Icc hs ht
  refine (Linear.segment_ftc (x:=X P Q i j) ?_ ((V_c P Q i j).mono a)).symm
  intro u hu
  exact ((P.P.regular.dx (P.common_left Q (a hu)) i).sub
    (Q.P.regular.dx (P.common_right Q (a hu)) j)).hasDerivWithinAt

lemma velocity_inc (i j : Fin A.n) (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    V P Q i j t - V P Q i j s - (∫ u in s..t, bgDiff P Q i j u) = delta P Q i j t - delta P Q i j s := by
  rw [delta,delta,sub_sub_sub_comm (dev P i t),dev_inc _ _ (P.common_left Q hs) (P.common_left Q ht),
    dev_inc _ _ (P.common_right Q hs) (P.common_right Q ht)]
  unfold V bgDiff
  rw [intervalIntegral.integral_sub
    ((P.P.cE i).mono ((uIcc_subset_Icc hs ht).trans (P.common_left Q))).intervalIntegrable
    ((Q.P.cE j).mono ((uIcc_subset_Icc hs ht).trans (P.common_right Q))).intervalIntegrable]
  abel

variable {P Q}
theorem transfer (p : 0 ≤ D) (x y : Fin A.n)
    (h : ∀ t ∈ P.commonSet Q, ‖delta P Q x y t‖ ≤ D)
    (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    phase P Q x y t ≤ Real.exp (rate A* |t-s|)*(phase P Q x y s + 2*D) := by
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn A)
    (add_nonneg (phase_nn P Q x y s) (by positivity)) (phase_c P Q x y) ?_ t ht
  intro u hu
  have arc := ((uIoc_subset_uIcc (a:=s) (b:=u)).trans (uIcc_subset_Icc hs hu))
  have j := ((bg_c P Q x y).norm.integrableOn_Icc (μ:=volume)).mono_set arc
  have k := ((V_c P Q x y).norm.integrableOn_Icc (μ:=volume)).mono_set arc
  have v := ((phase_c P Q x y).integrableOn_Icc (μ:=volume)).mono_set arc
  have yy : (∫ r in Set.uIoc s u, ‖V P Q x y r‖) + (∫ r in Set.uIoc s u, ‖bgDiff P Q x y r‖) ≤
      ∫ r in Set.uIoc s u, rate A * phase P Q x y r := by
    rw [← integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have l : ‖bgDiff P Q x y r‖ ≤ A.H*‖X P Q x y r‖ :=
      Tube.field_lip A.field (P.P.full (P.common_left Q (arc hr))) _ _
    change ‖V P Q x y r‖ + _ ≤ (1+A.H)*(‖X P Q x y r‖ + ‖V P Q x y r‖)
    linarith only [l,norm_nonneg (X P Q x y r),mul_nonneg A.field.nn (norm_nonneg (V P Q x y r))]
  have m : ‖X P Q x y u-X P Q x y s‖ ≤ ∫ r in Set.uIoc s u, ‖V P Q x y r‖ := by
    rw [move P Q _ _ hs hu]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have e : ‖V P Q x y u - V P Q x y s - (∫ r in s..u, bgDiff P Q x y r)‖ ≤ D+D := by
    rw [velocity_inc P Q _ _ hs hu]
    exact (norm_sub_le _ _).trans (add_le_add (h _ hu) (h _ hs))
  have b := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  change ‖X P Q x y u‖ + ‖V P Q x y u‖ ≤ ‖X P Q x y s‖ + ‖V P Q x y s‖ + 2*D + _
  linarith only [m,b,yy,norm_le_norm_sub_add (X P Q x y u) (X P Q x y s),
    norm_le_norm_sub_add (V P Q x y u) (V P Q x y s)]

end
end NewtonI.Speed.PairFlow


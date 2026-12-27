import NewtonI.Tree.Negative

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory

lemma velocityInt_nn : 0 ≤ velocityInt := ENNReal.toReal_nonneg

def twoCost (R : ℝ) := FreePin.U R * velocityInt
def threeCost (R : ℝ) := 2 * FreePin.K 1 R * velocityInt

lemma two_nn (h : F.Sound) : 0 ≤ twoCost F.R := by
  have hr := h.radius
  have := velocityInt_nn
  have ha := unitBallVolumeR3_nonneg
  have hh := zero_le_one.trans hr
  unfold twoCost FreePin.U; positivity

lemma three_nn (R : ℝ) : 0 ≤ threeCost R :=
  mul_nonneg (mul_nonneg (by norm_num) (FreePin.K_nn ..)) velocityInt_nn

lemma floor_one (h : F.Sound) : F.floorR ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le (SoundN h) (Real.one_le_rpow (SoundN h) h.df)

lemma two_fee (h : F.Sound) : radialFee F 2 ≤ ENNReal.ofReal (twoCost F.R) := by
  have c := FreePin.S_two (show 0 < F.floorR from lowerR_pos (SoundNp h))
    ((floor_one h).trans h.radius)
  unfold radialFee twoCost FreePin.U
  rw [ENNReal.ofReal_mul' velocityInt_nn]
  exact mul_le_mul_left c _

lemma three_fee (h : F.Sound) :
    radialFee F 3 ≤ ENNReal.ofReal (threeCost F.R * Real.log F.N) := by
  have hn := SoundNp h
  have hp := Real.rpow_pos_of_pos hn F.δ
  have hl := (one_lt_log_of_three_le h.n).le
  have n : 3 ≤ F.N*F.N^F.δ :=
    h.n.trans (le_mul_of_one_le_right hn.le (Real.one_le_rpow (SoundN h) h.df))
  have hq : 1 / (F.N*F.N^F.δ) ≤ F.R := by
    rw [one_div]
    exact (floor_one h).trans h.radius
  have hs := FreePin.cube n zero_lt_one h.radius hq
  rw [one_div] at hs
  have hg : Real.log (F.N * F.N ^ F.δ) ≤ 2 * Real.log F.N := by
    rw [Real.log_mul hn.ne' hp.ne',Real.log_rpow hn]
    nlinarith [h.shallow]
  unfold radialFee
  refine (mul_le_mul_left hs (ENNReal.ofReal velocityInt)).trans ?_
  rw [←ENNReal.ofReal_mul' velocityInt_nn]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (FreePin.K_nn ..))
    velocityInt_nn).trans_eq (by unfold threeCost;ring)

def constantFee (R T W : ℝ) := 4*twoCost R + 4*(T+W)*threeCost R

lemma count_log (h : F.Sound) : (blockCount F.N:ℝ) ≤ 2*Real.log F.N := by
  unfold blockCount
  have g := one_lt_log_of_three_le h.n
  linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log F.N by linarith)]

lemma summed_fee (h : F.Sound) {W : ℝ} (hw : 0 ≤ W) :
    F.Z⁻¹ * (twoCost F.R + (F.len⁻¹ * twoCost F.R * F.T +
      4*(F.T + W) * (threeCost F.R * Real.log F.N))) ≤
      constantFee F.R F.T W / F.A₀ := by
  have l := one_lt_log_of_three_le h.n
  have t := h.short
  have a := h.a0
  have g := two_nn h
  have l₀ := blockCount_pos h.n
  have l₁ : 0 < Real.log F.N := by linarith
  unfold constantFee PriceData.Z PriceData.len blockLen
  field_simp
  linarith [mul_le_mul_of_nonneg_right (count_log h) g,
    mul_le_mul_of_nonneg_right l.le g]

lemma stamped_fee (h : F.Sound) :
    F.Z⁻¹ * (twoCost F.R + (F.len⁻¹ * twoCost F.R * F.len +
      4*F.len * (threeCost F.R * Real.log F.N))) ≤
      constantFee F.R F.T 0 / ((blockCount F.N:ℝ)*F.A₀) := by
  have t := h.short
  have a := h.a0
  have g := two_nn h
  have l₀ := blockCount_pos h.n
  have l₁ := log_pos_of_three_le h.n
  unfold constantFee PriceData.Z PriceData.len blockLen
  field_simp
  linarith [mul_le_mul_of_nonneg_right (count_log h) g]

end
end NewtonI.Tree

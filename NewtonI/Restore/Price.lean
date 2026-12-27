import NewtonI.Restore.Data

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
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (stepTime length count_trail change_cost duration_cost linkAt no_repeat)
variable {L : Layout H.verts} {C U M s₀ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {B w a v h₁ f : ℝ}

lemma charge_price {N b : ℝ} (hN : 1 ≤ N) (b0 : 0 ≤ b)
    (tiny : 8 ≤ B) (w : B = N^v) (log : Real.log N ≤ B)
    (width : b^100 ≤ B) (hd : 5*v ≤ d) :
    2*Prefix.charge N b (N^d) ≤ N^(-(1/2:ℝ)+d) := by
  have n : 0 < N := by linarith
  have b' : 0 ≤ B := by linarith
  calc
    _ ≤ B*B*Real.sqrt (B*N^d/N) := by
      unfold Prefix.charge
      rw [← mul_assoc]
      gcongr
      linarith
    _ ≤ _ := by
      rw [w,Real.sqrt_eq_rpow,← Real.rpow_add n,← Real.rpow_add n,
        ← Real.rpow_sub_one n.ne',← Real.rpow_mul n.le,← Real.rpow_add n]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hd])

lemma fee_price {K : ℕ} (k : 2+2*(K:ℝ) ≤ B)
    (p : 0 ≤ D) : firstFee K D ≤ B*D :=
  mul_le_mul_of_nonneg_right k p

lemma angle_price (h : 8 ≤ B) (p : 0 ≤ D) (nn : 0 ≤ r)
    (m : r ≤ B*D) (hc : 0 ≤ C) (c : C ≤ B) (ha : 0 ≤ a) (u : a ≤ B)
    (n : 0 ≤ 2*Y*v) (z : 2*Y*v ≤ D) :
    angleCost a r Y v C ≤ B^10*D := by
  have hb : 1 ≤ B := by linarith
  have b0 : 0 ≤ B := by linarith
  have e : 2*a*Y*v ≤ B*D := by
    rw [show 2*a*Y*v = a*(2*Y*v) by ring]
    exact mul_le_mul u z n b0
  have q : 0 ≤ 2*a*Y*v := by
    rw [show 2*a*Y*v = a*(2*Y*v) by ring]
    exact mul_nonneg ha n
  have t : 0 ≤ nearCost a r Y v := add_nonneg (by positivity) q
  have m₁ : nearCost a r Y v ≤ 5*B*D := by unfold nearCost; linarith only [m,e]
  calc
    _ ≤ D+B*(5*B*D)*B := add_le_add z (by gcongr)
    _ ≤ (B^3*D)+B*(5*B*D)*B := by
      gcongr
      exact le_mul_of_one_le_left p (one_le_pow₀ hb)
    _ = 6*B^3*D := by ring
    _ ≤ B*B^3*D := by gcongr; linarith
    _ ≤ _ := by rw [← pow_succ']; gcongr; norm_num

lemma pair_price (h : 8 ≤ B) (p : 0 ≤ D) (nn : 0 ≤ r)
    (m : r ≤ B*D) (hc : 0 ≤ C) (c : C ≤ B) (_ha : 0 ≤ a) (u : a ≤ B)
    (n : 0 ≤ f) (z : f ≤ B*D) :
    a*(C*B^3*(4*r+f)) ≤ B^10*D := by
  have hb : 1 ≤ B := by linarith
  have b0 : 0 ≤ B := by linarith
  calc
    _ ≤ B*(B*B^3*(4*(B*D)+B*D)) := by gcongr
    _ = 5*B^6*D := by ring
    _ ≤ B*B^6*D := by gcongr; linarith
    _ ≤ _ := by rw [← pow_succ']; gcongr; norm_num
end
end NewtonI.Restore



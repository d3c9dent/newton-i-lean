import NewtonI.Restore.Room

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
variable {m j' : ℕ}

lemma transfer_fee (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (g : ReadSame P Q (gaugeAt p l u t₀) x)
    (cells : Cells P Q p) (angles : SameAngles P Q bg p (remaining p))
    (h : Room P bg p.i (trackCost bg Mp ch.B) ch.c)
    (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C) (hd : Band bg d) (rate : AtRate bg p l d)
    (y : 0 ≤ Y) (held : Held P Q H.verts Y) : Residual P Q H (transferFee bg p P.N d Y) := by
  have r := room_inputs a b h bulk y s.tight hd.1
  have q : under bg p P.N Y ≤ localFee bg p P.N d Y :=
    le_add_of_nonneg_left (Real.rpow_nonneg P.nn.le _)
  have k := local_of_ready a b s g cells angles h.charge r held (gap_eps hd.1 s.tight)
    (fun j _ => (pinB_le _ _ _).trans hd.1) rate q
  have f := deliver k (le_mul_of_one_le_left r.nn (one_le_pow₀ (by linarith [h.min])))
    (upper_angle h a.script.valid.1 y r.nn q) (upper_pair h a.script.valid.1 hd y r.nn q)
  intro i t ht
  apply (f i t ht).trans
  unfold transferFee
  rw [show (11:ℕ) = 10+1 from rfl,pow_succ' _ 10,mul_assoc]
  exact fee_price h.k (mul_nonneg (pow_nonneg (show 0 ≤ pinSize bg p.i P.N by linarith [h.min]) 10) r.nn)

lemma shrink_fee {N v : ℝ} (hN : 1 ≤ N) (v0 : 0 < v) (b : 8 ≤ N^v)
    (g : 100000*v < d) (y : 0 ≤ Y) :
    (N^v)^13 * (primitive N d + 2*Y*N^(-100*v)) ≤ coarse N d + Y/2 := by
  have n : 0 < N := by linarith
  have s : N^(-87*v) ≤ 1/4 := by
    rw [show -87*v = -(87*v) by ring,Real.rpow_neg n.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith only [b] : 4 ≤ N^v).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
  rw [mul_add]
  apply add_le_add
  · rw [primitive,coarse,← Real.rpow_mul_natCast n.le,← Real.rpow_add n]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [g,v0])
  rw [mul_left_comm,← Real.rpow_mul_natCast n.le,← Real.rpow_add n]
  push_cast
  rw [show v*13 + -100*v = -87*v by ring]
  exact (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*Y)).trans_eq (by ring)

lemma price_reach (h : Room P bg p.i U ch.c) (hi : p.i ≤ (Gcut bg))
    (hd : bPlus bg ≤ d) (y : 0 ≤ Y) :
    originCost bg A U * (2*(100*ch.c*Real.log P.N + 1)*transferFee bg p P.N d Y) ≤
      coarse P.N d + Y/2 := by
  let b := pinSize bg p.i P.N
  have b0 : 0 ≤ b := by unfold b; linarith [h.min]
  have o : 0 ≤ originCost bg A U := (Real.exp_pos _).le
  have t : 0 ≤ transferFee bg p P.N d Y := mul_nonneg (pow_nonneg b0 _) (reg_nn P bg p d y)
  have w : 0 ≤ 2*(100*ch.c*Real.log P.N + 1) := by
    have := Real.log_nonneg P.one
    have := ch.hc
    positivity
  calc
    _ ≤ b*(b*transferFee bg p P.N d Y) :=
      mul_le_mul h.origin (mul_le_mul_of_nonneg_right h.walk t) (mul_nonneg w t) b0
    _ = b^13*localFee bg p P.N d Y := by
      change b*(b*(b^11*_)) = _
      ring
    _ ≤ _ := shrink_fee P.one (pinLevels_pos bg _) h.min (gap_d hd hi) y
end
end NewtonI.Restore



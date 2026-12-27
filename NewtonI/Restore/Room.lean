import NewtonI.Restore.Band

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

structure Room (P : Trial A) (bg : Background) (m : ℕ) (U c : ℝ) : Prop where
  charge : Slow.charge bg A
  min : 8 ≤ pinSize bg m P.N
  log : Real.log P.N ≤ pinSize bg m P.N
  k : 2+2*(P.q.K:ℝ) ≤ pinSize bg m P.N
  h : 4 + A.H ≤ pinSize bg m P.N
  price : A.b^100 ≤ pinSize bg m P.N
  base : A.b^Slow.basePower bg ≤ pinSize bg m P.N
  width : A.R*A.b^Slow.widthPower (Prefix.profilePower A) ≤ pinSize bg m P.N
  load : loadPrice bg A.b ≤ pinSize bg m P.N
  reserve : allowance A.n P.q.γ P.q.C₁ A.T ≤ primitive P.N (bPlus bg)
  walk : 2*(100*c*Real.log P.N + 1) ≤ pinSize bg m P.N
  origin : originCost bg A U ≤ pinSize bg m P.N

lemma reg_nn (P : Trial A) (bg : Background) (p : PinLedger.Plan H) (d : ℝ)
    (y : 0 ≤ Y) : 0 ≤ localFee bg p P.N d Y := by
  have := P.nn
  unfold localFee under primitive
  positivity

lemma room_inputs (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (h : Room P bg p.i U ch.c) (bulk : ∃ G C, P.BulkBounds G C ∧ Q.BulkBounds G C)
    (y : 0 ≤ Y) (t : Tight bg err) (hd : bPlus bg ≤ d) :
    Inputs P Q d (localFee bg p P.N d Y) := by
  have e : primitive P.N d ≤ localFee bg p P.N d Y :=
    le_add_of_nonneg_right (by have := P.nn; unfold under; positivity)
  refine ⟨a.stop,b.stop,a.choice.trans b.choice.symm,bulk,
    h.reserve.trans ((Real.rpow_le_rpow_of_exponent_le P.one (add_le_add le_rfl hd)).trans e),?_,?_⟩
  · rw [Trial.F,a.choice]
    apply Real.rpow_le_rpow_of_exponent_le P.one
    change gamma bg err / 2 ≤ d
    linarith only [gap_eps hd t,eps_pos bg h₀,four_gamma bg h₀]
  refine (charge_price P.one (by linarith [A.b1]) h.min (v:=pinLevels bg (p.i+1))
    rfl h.log h.price ?_).trans e
  linarith only [pinLevels_pos bg (p.i+1),gap_d hd a.script.valid.1]

lemma upper_angle (h : Room P bg p.i U M) (hm : p.i ≤ (Gcut bg))
    (y : 0 ≤ Y) (D0 : 0 ≤ D) (room : under bg p P.N Y ≤ D) :
    angleCost A.H (firstFee P.q.K D) Y (P.N^(-pinLevels bg p.i)) (loadPrice bg A.b) ≤
      pinSize bg p.i P.N ^ 10 * D := by
  have n := P.nn
  have b : 0 ≤ A.b := le_trans zero_le_one A.b1
  refine angle_price h.min D0 (by unfold firstFee; positivity) (fee_price h.k D0)
    (by unfold loadPrice; positivity) h.load A.field.nn (by linarith [h.h]) (by positivity) ?_
  apply le_trans _ room
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le P.one
    (by
      have g := level_gap bg hm
      change 1000000000 * pinLevels bg (p.i+1) < pinLevels bg p.i/1000 at g
      linarith only [g,pinLevels_pos bg (p.i+1)])) (by positivity)

lemma upper_pair (h : Room P bg p.i U M) (hm : p.i ≤ (Gcut bg)) (d0 : Band bg d)
    (y : 0 ≤ Y) (D0 : 0 ≤ D) (room : under bg p P.N Y ≤ D) :
    pairCost bg P (firstFee P.q.K D) Y (pinLevels bg (p.i+1)) ≤
      pinSize bg p.i P.N ^ 10 * D := by
  have n := P.nn
  have b : 0 ≤ A.b := le_trans zero_le_one A.b1
  have a := A.field.pos
  have w := A.field.nn
  have m : P.N^(3*pinLevels bg (p.i+1)) = pinSize bg p.i P.N ^ 3 := by
    rw [pinSize,← Real.rpow_mul_natCast n.le]; push_cast; rw [mul_comm]
  unfold pairCost
  rw [m]
  refine pair_price h.min D0 (by unfold firstFee; positivity) (fee_price h.k D0)
    (by positivity) h.base (by positivity) h.h (by unfold Slow.diffCost Slow.scale; positivity) ?_
  have t : Slow.scale P.N (pinLevels bg (p.i+1)) * Y ≤ D := by
    rw [mul_comm]
    exact (mul_le_mul (by linarith : Y ≤ 2*Y)
      (Real.rpow_le_rpow_of_exponent_le P.one (gap_nu d0 hm))
      (Real.rpow_nonneg n.le _) (by positivity)).trans room
  unfold Slow.diffCost
  rw [← mul_assoc, mul_assoc (A.R * _)]
  exact mul_le_mul h.width t (by unfold Slow.scale; positivity) (by linarith [h.min])

end
end NewtonI.Restore

import NewtonI.Seed.Growth

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}

def StampBudget (ch : FixedChoice bg err h₀) (n : ℕ) :=
  2 * (k1 bg err : ℝ)^2 ≤ Physical.eps bg err * ch.c^2 * Real.log n ^ 2

lemma stamp_budget (ch : FixedChoice bg err h₀) :
    ∀ᶠ n : ℕ in atTop, StampBudget ch n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (large_square29 (mul_pos (eps_pos bg h₀) (pow_pos ch.hc 2)) (2 * (k1 bg err:ℝ)^2))

lemma big_B (ch : FixedChoice bg err h₀) :
    8 * (k1 bg err:ℝ)^2 ≤ Physical.eps bg err * ch.B^2 := by
  have k : 0 < ch.B := zero_lt_one.trans_le ch.hB
  have w := (div_lt_iff₀ (sq_pos_of_pos k)).mp ch.hBk1
  have z : dTree bg err - dRank bg err ≤ Physical.eps bg err := by
    unfold dRank
    linarith only [dTree_eps bg h₀,eps_pos bg h₀]
  linarith only [w,mul_le_mul_of_nonneg_right z (sq_nonneg ch.B)]

lemma Grown.lower (h : Grown P bg I J) (t : StampBudget ch A.n) :
    P.N ^ (-Physical.eps bg err) * base P bg J ≤
      selectionZ (P.marked (nu bg)) J (ranks bg err h₀).r (tilt P bg J)
        (P.paperWeight (ranks bg err h₀) ch.c ch.B) := by
  have b : 0 < ch.B := zero_lt_one.trans_le ch.hB
  have sz := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ J.edgeSet.ncard)
    ((Nat.cast_le (α:=ℝ)).mpr (h.size.trans (k1_ge_seed bg err))) 2
  have p := penalty_exponent_le (Nat.cast_nonneg (α:=ℝ) J.edgeSet.ncard) ch.hc b
    (eps_pos bg h₀) (Real.log_pos P.G.N_one)
    ((mul_le_mul_of_nonneg_left sz (by norm_num : (0:ℝ) ≤ 8)).trans (big_B ch))
    ((mul_le_mul_of_nonneg_left sz (by norm_num : (0:ℝ) ≤ 2)).trans t)
  exact seed_sum_lower_bound (P.marked (nu bg)) J h.connected _ (h.rank_le h₀)
    (Real.rpow_pos_of_pos P.nn (zeta bg)) ch.hc b P.G.N_one P.eventW P.partW P.part_nn
    P.part_sum (tilt P bg J) (by intro i; unfold tilt tilt29; positivity)
    (by simp [tilt,rank,tilt29,seedRank29,mark29]) p

lemma Grown.half (h : Grown P bg I J) (t : StampBudget ch A.n) :
    P.N ^ (-Physical.eps bg err) * base P bg J / 2 ≤
      halfZ P bg h₀ ch.c ch.B J (tilt P bg J) :=
  div_le_div_of_nonneg_right (h.lower t) (by norm_num)

end
end NewtonI.Seed

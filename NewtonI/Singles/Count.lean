import NewtonI.Singles.Invoices

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
variable {e : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}

lemma level_bound {n : ℕ} (hn : 3 ≤ (n:ℝ)) :
    (Fintype.card (Levels n):ℝ) ≤ 5 * Real.log n := by
  have ha := one_lt_log_of_three_le hn
  have hi := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by linarith : 1 ≤ (n:ℝ)))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.logb 2 (n:ℝ) ≤ 2*Real.log n := by
    rw [Real.logb,div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (zero_le_one.trans ha.le),ha]
  have c (k : ℕ) : Fintype.card (Option (Fin k)) = k+1 := by simp
  have g : Fintype.card (Levels n) = Weights.bins n + 1 := c _
  rw [g,Weights.bins]
  push_cast
  linarith

lemma count_cost {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Levels n):ℝ) ≤ 5 * (n:ℝ)^(d/8) := by
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (log_absorb (show 0 < d/8 by positivity))] with n k l
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast k
  have q := one_lt_log_of_three_le p
  refine (level_bound p).trans (mul_le_mul_of_nonneg_left (le_trans ?_ l) (by norm_num))
  exact (le_trans (by nlinarith only [q] : Real.log n ≤ (1+Real.log n)^2)
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr q.le)))

lemma total_cost {L d : ℝ} (hl : 0 ≤ L) (hn : 1 ≤ (n:ℝ))
    (count : (Fintype.card (Levels n):ℝ) ≤ 5 * (n:ℝ)^(d/8)) (g : ℕ) :
    (Fintype.card (Levels n):ℝ≥0∞) *
      ((g:ℝ≥0∞) * ENNReal.ofReal (L * (n:ℝ)^(-(3*d/4)+d/8))) / ENNReal.ofReal (1/4) ≤
      ENNReal.ofReal ((20*g*L) * (n:ℝ)^(-(d/2))) := by
  have p : 0 < (n:ℝ) := by linarith
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_natCast,div_eq_mul_inv,
    ←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/4),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ (g:ℝ)),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right count (by positivity)) (by positivity)).trans_eq ?_)
  rw [show -(d/2) = d/8+(-(3*d/4)+d/8) by ring, Real.rpow_add p (d/8) (-(3*d/4)+d/8)]
  ring

end
end NewtonI.Singles



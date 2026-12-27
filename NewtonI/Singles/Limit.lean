import NewtonI.Singles.Coin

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
open FirstEquality (power)

variable (al : Coins bg err a A.n) (m : Physical.Matches bg A A.n) (b : A.b = (qChoice bg err h₀).b A.n)
include al m b
lemma Coins.labels : (A.keys.card:ℝ)+1 ≤ (A.n:ℝ)^(xi bg err/8) := by
  have g : 1 ≤ (A.n:ℝ) := by linarith only [al.ge]
  have x := A.key_count
  rw [b,matches_tube m,m.2.2.2.1] at x
  have v : 0 ≤ Cover.prefactor bg.M := by unfold Cover.prefactor; positivity
  let N := (A.n:ℝ)
  have l := xi_pos bg h₀
  have u : ((qChoice bg err h₀).b A.n)^(60*bg.pTube+6) ≤ N^(xi bg err/16) := by
    change (N^kappa bg err)^(60*bg.pTube+6) ≤ _
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le g (by push_cast; exact (ledger_bound bg h₀).1)
  have he := x.trans (mul_le_mul_of_nonneg_left u v)
  calc
    _ ≤ (Cover.prefactor bg.M + 1)*N^(xi bg err/16) := by
      have h : 1 ≤ N^(xi bg err/16) := Real.one_le_rpow g (by positivity)
      linarith only [he,h]
    _ ≤ N^(xi bg err/16)*N^(xi bg err/16) :=
      mul_le_mul_of_nonneg_right al.keys (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring

lemma Coins.expense (u : Levels A.n) :
    ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ power A.n (chargeExp bg err u) := by
  apply ENNReal.ofReal_le_ofReal
  have q := al.ge
  have p : 0 < (A.n:ℝ) := zero_lt_one.trans_le q
  cases u with
  | none =>
    simp only [mode,Special.cost,chargeExp]
    have y : A.b ^ (31 * Settings.power bg.p + 27) ≤ (A.n:ℝ) ^ (xi bg err / 16) := by
      rw [b]
      change ((A.n:ℝ)^kappa bg err)^_ ≤ _
      rw [←Real.rpow_mul_natCast p.le]
      exact Real.rpow_le_rpow_of_exponent_le q (by push_cast; exact (ledger_bound bg h₀).2.1)
    rw [tiny_factor m]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul al.tiny y
      (pow_nonneg A.bp.le _) (by positivity)) (inv_nonneg.mpr p.le)).trans_eq ?_
    rw [←Real.rpow_neg_one,←Real.rpow_add p,←Real.rpow_add p]
    congr 1;ring
  | some j =>
    simp only [mode,Special.cost,chargeExp]
    refine (mul_le_mul_of_nonneg_right al.passage (by positivity)).trans_eq ?_
    rw [←Real.rpow_add p]
    congr 1;ring

lemma Coins.small (u : Levels A.n) :
    ENNReal.ofReal ((mode u).cost A bg a (df bg err)) ≤ 1 := by
  refine (al.expense m b u).trans (ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos al.ge ?_))
  cases u <;> simp only [chargeExp] <;> linarith [xi_le_one bg h₀,df_pos bg h₀]

end
end NewtonI.Singles

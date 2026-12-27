import NewtonI.Singles.Mass
import NewtonI.Plain.Budget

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

lemma ledger_bound (bg : Background) (h : 0 < err) :
    kappa bg err * (60 * (bg.pTube:ℝ) + 6) ≤ xi bg err/16 ∧
    kappa bg err * (31 * (Settings.power bg.p:ℝ) + 27) ≤ xi bg err/16 ∧
    df bg err ≤ xi bg err / 16 := by
  have k := kappa_ledger bg h
  unfold ledgerPower at k
  have v := kappa_pos bg h
  have u := mul_pos v (power_p_pos bg)
  have w := mul_nonneg v.le (Nat.cast_nonneg (α:=ℝ) bg.pTube)
  refine ⟨?_,?_,(df_le_kappa bg h).trans ?_⟩ <;> linarith only [k,u,v,w]

def constantTiny (bg : Background) (a : ℝ) :=
  288 * (bg.T+a) * unitBallVolumeR3^2 * 9^6

lemma tiny_factor (m : Matches bg A A.n) :
    tinyCoeff A a = constantTiny bg a * A.b ^ (31 * Settings.power bg.p + 27) := by
  have e : Physical.Prefix.profilePower A = bg.p := by
    unfold Physical.Prefix.profilePower Background.p
    rw [m.2.1,m.2.2.1]
  unfold tinyCoeff tinyScale stretch Local.Edges.common constantTiny
  rw [m.2.1,e,pow_add,mul_comm 31,pow_mul]
  ring

def chargeExp (bg : Background) (err : ℝ) {n : ℕ} : Levels n → ℝ
  | none => -1 + xi bg err/8
  | some _ => -1 - 7*df bg err/8

structure Coins (bg : Background) (err a : ℝ) (n : ℕ) : Prop where
  ge : 1 ≤ (n:ℝ)
  keys : Cover.prefactor bg.M + 1 ≤ (n:ℝ)^(xi bg err / 16)
  tiny : constantTiny bg a ≤ (n:ℝ)^(xi bg err / 16)
  passage : depthCoeff bg ≤ (n:ℝ)^(df bg err / 8)

lemma coins (bg : Background) (he : 0 < err) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, Coins bg err a n := by
  have x := xi_pos bg he
  have z := df_pos bg he
  have f := (tendsto_rpow_atTop (by positivity : 0 < xi bg err/16)).comp tendsto_natCast_atTop_atTop
  have g := (tendsto_rpow_atTop (by positivity : 0 < df bg err/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,f.eventually_ge_atTop (Cover.prefactor bg.M + 1),
    f.eventually_ge_atTop (constantTiny bg a),g.eventually_ge_atTop (depthCoeff bg)]
    with n m k l y
  exact ⟨by exact_mod_cast m,k,l,y⟩

end
end NewtonI.Singles

import NewtonI.Singles.Limit
import NewtonI.Plain.Front
import NewtonI.Singles.Gain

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
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)
variable {J : ℝ≥0∞} (f : Plain.Quote A.D.B ch Mp C₀ a J)
variable (al : Allow ch a A.n) (m : Physical.Matches bg A A.n) (b₀ : A.b = (qChoice bg err h₀).b A.n)
    (c₀ : Coins bg err a A.n)

def baseExp (t : Entry bg h₀ g H) :=
  1 + 4*dg bg err + xi bg err/8 * (slots t).card + zeta bg * (omitted t.q).card +
    25*lam bg * bridges t.q



include al m b₀ f c₀ in
lemma upfront (t : Entry bg h₀ g H) (band : Restore.Band bg δ) (y : ℝ≥0∞) :
    (Fintype.card (Badge A t):ℝ≥0∞) *
      debit A ch Mp C₀ a δ t ((J^Fintype.card H.verts)^2 * y) ≤
    (basePrice J * ENNReal.ofReal (A.n:ℝ)⁻¹)^Fintype.card H.verts *
      (power A.n (baseExp t) * y) := by
  let L := Fintype.card H.verts
  let U := J ^ L
  have np : 0 < (A.n:ℝ) := by linarith only [al.ge]
  have keys : (Fintype.card (Badge A t):ℝ≥0∞) ≤ U * power A.n (xi bg err/8 * (slots t).card) := by
    have c := ENNReal.ofReal_le_ofReal (c₀.labels m b₀)
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at c
    rw [count_badges,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one,power_times]
    exact mul_le_mul' (f.edges t f.two) (pow_le_pow_left' c _)
  have coeff : tariff bg t ≤ U * power A.n (zeta bg * (omitted t.q).card) := by
    rw [Plain.tariff,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    exact mul_le_mul' (f.full t f.word) le_rfl
  have step : ENNReal.ofReal (treePrice bg h₀ C₀ t.q) ≤ U * power A.n (4*dg bg err) := by
    rw [treePrice,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul' (f.edges t f.speed) le_rfl
  have density : densityLoss A H bg Mp ch.B ≤ U * U :=
    mul_le_mul' (pow_le_pow_left' f.cap _) (f.fixed t f.spread)
  have links : expense t.q (office A bg ch a δ) ≤
      (ENNReal.ofReal (A.n:ℝ)⁻¹ ^ L * power A.n 1) *
        power A.n (25*lam bg * bridges t.q) := by
    rw [expense,power_times,spend_one np _ _ (edge_v t)]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (al.office_bound m b₀ band) _)
  unfold debit
  refine (mul_le_mul' keys (mul_le_mul' coeff (mul_le_mul' step (mul_le_mul' density
    (mul_le_mul' links le_rfl))))).trans_eq ?_
  simp only [Plain.basePrice,baseExp,power_plus np,mul_pow,←pow_mul,mul_comm 7
    (Fintype.card H.verts)]
  unfold U L
  ring

end
end NewtonI.Singles


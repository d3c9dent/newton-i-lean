import NewtonI.Seed.Budget
import NewtonI.Plain.Front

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
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

variable (al : SeedAllow ch a A.n) (m : Physical.Matches bg A A.n) (b : A.b = (qChoice bg err h₀).b A.n)
  (f : Quote A.D.B ch Mp C₀ a J₀)

def baseExp (t : Pass bg h₀ H) :=
  1 + 4*dg bg err + sliceExp bg err * (slots t).card +
    (Physical.eps bg err + (alpha bg + zeta bg)*(level t:ℝ)) +
    (12*rate bg t.cut + sliceExp bg err) * bridges t.q

def basePrice (J₀ : ℝ≥0∞) := J₀^8

include al m b f in
lemma upfront (t : Pass bg h₀ H) (y : ℝ≥0∞) :
    (Fintype.card (Badge A t):ℝ≥0∞) *
      debit A ch Mp C₀ a t ((J₀^Fintype.card H.verts)^2 * y) ≤
    (basePrice J₀ * ENNReal.ofReal (A.n:ℝ)⁻¹)^Fintype.card H.verts *
      (power A.n (baseExp t) * y) := by
  let L := Fintype.card H.verts
  let U := J₀ ^ L
  have np : 0 < (A.n:ℝ) := by linarith only [al.ge]
  have keys : (Fintype.card (Badge A t):ℝ≥0∞) ≤ U * power A.n (sliceExp bg err * (slots t).card) := by
    have c := ENNReal.ofReal_le_ofReal (al.labels m b)
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at c
    rw [count_badges,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one,power_times]
    exact mul_le_mul' (edges_all f t f.two) (pow_le_pow_left' c _)
  have coeff : ENNReal.ofReal (rent t) ≤ (U*U) *
      power A.n (Physical.eps bg err + (alpha bg + zeta bg)*(level t:ℝ)) := by
    rw [rent,Specification.inflate,add_zero,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    exact mul_le_mul' (mul_le_mul' (fixed f t f.two) (full f t f.word)) le_rfl
  have step : ENNReal.ofReal (treePrice bg h₀ C₀ t.q) ≤ U * power A.n (4*dg bg err) := by
    rw [treePrice,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul' (edges_all f t f.speed) le_rfl
  have density : densityLoss A H bg Mp ch.B ≤ U * U :=
    mul_le_mul' (pow_le_pow_left' f.cap _) (fixed f t f.spread)
  have links : expense t.q (office A bg ch a (rate bg t.cut)) ≤
      (ENNReal.ofReal (A.n:ℝ)⁻¹ ^ L * power A.n 1) *
        power A.n ((12*rate bg t.cut + sliceExp bg err) * bridges t.q) := by
    rw [expense,power_times,spend_one np _ _ (edge_v t)]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (al.office_bound m b (rate_band bg t.cut)) _)
  unfold debit
  refine (mul_le_mul' keys (mul_le_mul' coeff (mul_le_mul' step (mul_le_mul' density
    (mul_le_mul' links le_rfl))))).trans_eq ?_
  simp only [basePrice,baseExp,power_plus np,mul_pow,←pow_mul,mul_comm 8
    (Fintype.card H.verts)]
  unfold U L
  ring

end
end NewtonI.Seed

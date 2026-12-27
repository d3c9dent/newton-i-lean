import NewtonI.Seed.Profit
import NewtonI.Plain.Invoices
import CoulombR3.Section3.SeedSummation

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
def marginal (ch : FixedChoice bg err h₀) (Mp : ℕ) (J₀ : ℝ≥0∞) (t : Pass bg h₀ H) :=
  (J₀^Fintype.card H.verts)^2 * min (power A.n (-Specification.save (level t) + target t))
    (power A.n (3*dg bg err/2 + ceiling bg) *
      ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B)))

lemma debit_mono (t : Pass bg h₀ H) {x y : ℝ≥0∞} (h : x ≤ y) :
    debit A ch Mp C₀ a t x ≤ debit A ch Mp C₀ a t y :=
  mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h _) _) _) _

lemma price_finite (f : Quote F ch Mp C₀ a J₀) :
    0 < (basePrice J₀).toReal ∧ basePrice J₀ ≠ ⊤ := by
  have lt : 0 < J₀ := zero_lt_one.trans_le f.one
  exact ⟨ENNReal.toReal_pos (pow_ne_zero _ lt.ne') (ENNReal.pow_ne_top f.fin),ENNReal.pow_ne_top f.fin⟩

include al m b f in
lemma table (t : Pass bg h₀ H)
    (sz : Fintype.card H.verts ≤ 101*blockCount A.n) :
    (Fintype.card (Badge A t):ℝ≥0∞) * debit A ch Mp C₀ a t (marginal ch Mp J₀ t) ≤
      ENNReal.ofReal (Specification.entryFee (basePrice J₀).toReal (win bg) (2 + ceiling bg) (allowanceU bg Mp ch.B)
        (blockCount A.n) (Specification.encode ⟨H,t⟩)) := by
  let L := Fintype.card H.verts
  let v := Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B)
  let y := min (power A.n (-Specification.save (level t) + target t))
    (power A.n (3*dg bg err/2 + ceiling bg) * ENNReal.ofReal v)
  have h := upfront al m b f t y
  have u : 1 ≤ (A.n:ℝ) := by linarith only [al.ge]
  have p : 0 < (A.n:ℝ) := zero_lt_one.trans_le u
  have e := price_finite f
  rw [Specification.entryFee,ite_eq_left (show Fintype.card (Specification.encode ⟨H,t⟩).1 ≤ 101*blockCount A.n from sz)]
  change _ ≤ ENNReal.ofReal (((basePrice J₀).toReal/A.n)^L *
    min ((A.n:ℝ)^win bg) ((A.n:ℝ)^(2 + ceiling bg)*v))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),div_eq_mul_inv,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal e.2]
  refine h.trans (mul_le_mul' le_rfl ?_)
  rcases le_total ((A.n:ℝ)^win bg) ((A.n:ℝ)^(2 + ceiling bg)*v) with l|l
  · rw [min_eq_left l]
    exact (mul_le_mul' le_rfl (min_le_left ..)).trans
      ((power_plus p _ _).symm.le.trans (power_le u (winning t).1))
  rw [min_eq_right l,ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl (min_le_right ..)).trans ?_
  rw [← mul_assoc,← power_plus p]
  exact mul_le_mul' (power_le u (winning t).2) le_rfl

end
end NewtonI.Seed

import NewtonI.Singles.Spend
import NewtonI.Singles.Exponent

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

def goal (bg : Background) (err : ℝ) := -(3*df bg err/4)

lemma merge {b e r d y J : ℝ≥0∞} {k : ℕ}
    (a : b*d ≤ (basePrice J * ENNReal.ofReal (n:ℝ)⁻¹)^k * y)
    (h : e ≤ J^k) :
    b*(e*(r*d)) ≤ (principal J * ENNReal.ofReal (n:ℝ)⁻¹)^k * (r*y) := by
  rw [show b*(e*(r*d)) = e*(r*(b*d)) by ac_rfl]
  refine (mul_le_mul' h (mul_le_mul' le_rfl a)).trans_eq ?_
  rw [principal,mul_assoc J,mul_pow J]
  ac_rfl

include al m b₀ f c₀ in
lemma table (t : Entry bg h₀ g H) (band : Restore.Band bg δ) (u : Levels A.n)
    (sz : Fintype.card H.verts ≤ 101*blockCount A.n) :
    (Fintype.card (Badge A t):ℝ≥0∞) * ((Fintype.card (Ed t.q):ℝ≥0∞) *
      (premium bg err u g * debit A ch Mp C₀ a δ t (marginal ch Mp J t u))) ≤
      ENNReal.ofReal (entryFee (principal J).toReal (goal bg err) 2 (allowanceU bg Mp ch.B + 3)
        (blockCount A.n) (encode ⟨H,t⟩)) := by
  let L := Fintype.card H.verts
  let v := Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B + 3)
  let y := min (power A.n (chargeExp bg err u + (gain t u + 3*dg bg err/2)))
    (power A.n (3*dg bg err/2) * ENNReal.ofReal v)
  have h := upfront f al m b₀ c₀ t band y
  have w := merge (r:=power A.n (mark bg err u g)) h (sources f t)
  have le := c₀.ge
  have p : 0 < (A.n:ℝ) := zero_lt_one.trans_le le
  have e := principal_finite f
  rw [entryFee,ite_eq_left (show Fintype.card (encode ⟨H,t⟩).1 ≤ 101*blockCount A.n from sz)]
  change _ ≤ ENNReal.ofReal (((principal J).toReal/A.n)^L *
    min ((A.n:ℝ)^goal bg err) ((A.n:ℝ)^(2:ℝ)*v))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),div_eq_mul_inv,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal e.2]
  refine w.trans (mul_le_mul' le_rfl ?_)
  rw [←mul_assoc,←power_plus p]
  rcases le_total ((A.n:ℝ)^goal bg err) ((A.n:ℝ)^(2:ℝ)*v) with l|l
  · rw [min_eq_left l]
    exact (mul_le_mul' le_rfl (min_le_left ..)).trans
      ((power_plus p _ _).symm.le.trans (power_le le (winning t u).1))
  rw [min_eq_right l,ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl (min_le_right ..)).trans ?_
  rw [← mul_assoc,← power_plus p]
  exact mul_le_mul' (power_le le (winning t u).2) le_rfl

end
end NewtonI.Singles

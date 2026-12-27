import NewtonI.Seed.Admit
import CoulombR3.Section3.PinsBorel
import CoulombR3.Section3.SeedOriginal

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

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t} {u : Pins.Times A.n}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)

open Specification (omittedIntegral probabilities probability normalized joint_projection omitted_live)
variable {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}

abbrev law (P : Trial A) (q : Branch H) :=
  Measure.pi (fun i => (treeSignal P q i).law)

def part (P : Trial A) (t : Pass bg h₀ H) (U : Set (Pins.Times A.n)) (b : ℝ≥0∞)
    (v : TreeVolume.Times t.q) :=
  ENNReal.ofReal (coreInv P t) * min b 1 * omittedIntegral t.q P.eventμ U v

def loadCost (P : Trial A) (bg : Background) (err : ℝ) (J H : Full A.n)
    (U : Set (Pins.Times A.n)) (b : ℝ≥0∞) :=
  ENNReal.ofReal (amount P bg err J H) * min b 1 * Pins.timeProduct P.eventμ H U

lemma event_ne (P : Trial A) (i : PairId A.n) : P.eventμ i univ ≠ 0 := by
  intro e
  have p := P.event_pos i
  rw [← P.event_mass i,measureReal_def,e] at p
  simp at p

lemma weights_all (P : Trial A) (q : Branch H) :
    (∏ i ∈ omitted q, P.eventμ i univ) = ∏ i ∈ omitted q, ENNReal.ofReal (P.eventW i) := by
  have : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  apply Finset.prod_congr rfl
  intro i _
  rw [← P.event_mass i,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma amount_pos (P : Trial A) (bg : Background) (err : ℝ) (J H : Full A.n) :
    0 < amount P bg err J H := mul_pos (factor_pos ..) (pay_pos ..)

lemma Agrees.cost (h : Agrees P t) (p : PrefixOK P ch C₀) :
    ENNReal.ofReal (amount P bg err (subgraph t) H) * (∏ i ∈ omitted t.q, P.eventμ i univ) ≤
      ENNReal.ofReal (rent t) * ENNReal.ofReal (coreInv P t) := by
  have u := ENNReal.ofReal_le_ofReal (h.cancel p)
  rw [ENNReal.ofReal_mul (amount_pos ..).le,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (P.event_pos i).le),
    ENNReal.ofReal_mul (rent_pos _).le] at u
  rw [weights_all];exact u

theorem Agrees.fixed (h : Agrees P t) (p : PrefixOK P ch C₀) (m : MeasurableSet U) (b : ℝ≥0∞) :
    loadCost P bg err (subgraph t) H U b ≤
      ENNReal.ofReal (rent t) * ∫⁻ v, part P t U b v ∂law P t.q := by
  have : ∀ e, IsFiniteMeasure (P.eventμ e) := P.event_finite
  have e : Measure.pi (P.eventμ ∘ TreeVolume.label t.q) = law P t.q := by
    unfold law; simp_rw [tree_law];rfl
  unfold loadCost part
  rw [joint_projection t.span _ (event_ne P) m,e,lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ((min_le_right ..).trans_lt ENNReal.one_lt_top)))]
  rw [← mul_assoc, mul_right_comm _ (min b 1),← mul_assoc,← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (h.cost p) le_rfl) le_rfl

lemma prob_law (P : Trial A) (q : Branch H) : IsProbabilityMeasure (probabilities q P.eventμ) := by
  let ν (j : Rest (TreeVolume.label q)) := Pins.along H P.eventμ j.val
  have fi : ∀ j, IsFiniteMeasure (P.eventμ j) := P.event_finite
  have pn (j : Rest (TreeVolume.label q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,Pins.along,z] using event_ne P j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  change IsProbabilityMeasure (Measure.pi (fun j => probability (ν j)))
  infer_instance

lemma part_le (P : Trial A) (t : Pass bg h₀ H) (U : Set (Pins.Times A.n)) (b : ℝ≥0∞)
    (v : TreeVolume.Times t.q) :
    part P t U b v ≤ ENNReal.ofReal (coreInv P t) * min b 1 := by
  have := prob_law P t.q
  exact mul_le_of_le_one_right' (prob_le_one (μ:=probabilities t.q P.eventμ))

lemma part_live (h : part P t U b v₁ ≠ 0) : ∃ u ∈ U, project t.q u = v₁ :=
  omitted_live (fun e => h (by rw [part,e,mul_zero]))

lemma timesOf_meas (P : Trial A) (bg : Background) (B : ℝ) (p : PinLedger.Plan H)
    (pr : P.Prescribed Mp) : MeasurableSet (timesOf P bg B p pr) :=
  Pins.admissible_meas H A.D.B.hT P.P.sample B _
    (fun e => edgeException_meas P (P.label e) _) (fun e _ => P.goodQ_meas _ pr _ e)

end
end NewtonI.Seed


import NewtonI.Plain.Identity
import NewtonI.Plain.Retain
import NewtonI.Plain.Sections
import CoulombR3.Section3.PlainCompact
import NewtonI.Coarse.Stage

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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

open Pair Weights Passage
open scoped NewtonI.Descent
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ}
  {σ : Arc.Parameters}

/-- The actual stopped histories on the good starting event. -/
structure Population (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ) : Prop where
  meas : MeasurableSet E
  read : ∃ σ, Stop.Known X (qChoice bg err h₀) σ
  tuned : Tuned bg ch Mp C₀ A.n
  matched : Matches bg A A.n
  init : ∀ y ∈ E, (X y).P.x = y
  prior : ∀ y ∈ E, Stop.Usable (X y) ch C₀ C
  back : ∀ y ∈ E, (X y).P.a.a = a
  fan : ∀ y ∈ E, Fan.Bound (X y).w (fanM bg)

def observation (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) :=
  {p : Sample A.n × TreeVolume.Times t.q | p.1 ∈ E ∧ Region (X p.1) ch Mp D₀ f₀ t d p.2}

def photograph (X : Sample A.n → Trial A) (t : Entry bg h₀ g H)
    (p : Sample A.n × TreeVolume.Times t.q) :=
  imageAt (X p.1) t.turn t.x ∅ p.2 (plainLayout t p.2)

variable (w : Population X E ch Mp C₀ C a)
include w

lemma Population.measurable (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) :
    MeasurableSet (observation X E ch Mp D₀ f₀ t d) := by
  obtain ⟨σ,b⟩ := w.read
  exact (w.meas.preimage measurable_fst).inter
    (regionB (b.comp measurable_fst) ch Mp D₀ f₀ t d measurable_snd)

lemma Population.photoB (t : Entry bg h₀ g H) : Measurable (photograph X t) := by
  obtain ⟨σ,b⟩ := w.read
  exact imageB (b.comp measurable_fst) (decode t) (moves t) t.turn t.x ∅
    (measurable_const (a:=fun _ : H.verts => (0:ℝ))) measurable_snd

lemma Population.core (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) (δ : ℝ) :
    let S := observation X E ch Mp D₀ f₀ t d
    let c := FirstEquality.code t.q (rad H δ)
    let μ := Descent.samples A.D.B (Fin A.n)
    ∃ T Z, MeasurableSet T ∧ T ⊆ S ∧ MeasurableSet Z ∧
      (∀ᵐ p ∂μ.prod volume, p ∈ S → p ∈ T) ∧
      (∀ p ∈ T, ∀ z, c z = c (photograph X t p) → z ∈ Z) ∧
      ∀ z ∈ Z, ∃ p ∈ S, c (photograph X t p) = c z := by
  intro S c μ
  have mc : Measurable c := code_meas ..
  have m := w.measurable D₀ f₀ t d
  have b := mc.comp (w.photoB t)
  have : BorelSpace (Ed t.q → PhasePoint) := inferInstance
  have : BorelSpace (Ed t.q → Cell) := inferInstance
  have : BorelSpace ((Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (TreeVolume.Times t.q × PhasePoint × (Ed t.q → PhasePoint) ×
      (Ed t.q → Cell)) := Prod.borelSpace
  obtain ⟨K,mk,sub,ae⟩ := project_core (μ.prod volume) m b
  refine ⟨S ∩ (c ∘ photograph X t) ⁻¹' K,c ⁻¹' K,m.inter (mk.preimage b),inter_subset_left,
    mk.preimage mc,?_,?_,fun z h => sub h⟩
  · filter_upwards [ae] with p h using fun y => ⟨y,h y⟩
  intro p hp z e
  change c z ∈ K
  rw [e]
  exact hp.2

end
end NewtonI.Plain

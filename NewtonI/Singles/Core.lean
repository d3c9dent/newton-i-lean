import NewtonI.Singles.Active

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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
def film (X : Sample A.n → Trial A) (t : Entry bg h₀ g H) (h : Ed t.q)
    (p : Sample A.n × TreeVolume.Times t.q) :=
  imageAt (X p.1) (fromPin t h) t.x ∅ p.2 (plainLayout t p.2)

def reel (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :=
  ⋃ r : Pattern t.q, capture X E ch Mp t d h u r

variable (w : Population X E ch Mp C₀ C a)
include w

lemma core (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) (δ : ℝ) :
    let S := capture X E ch Mp t d h u
    let U := reel X E ch Mp t d h u
    let c := FirstEquality.code t.q (rad H δ)
    let μ := priorLaw A
    ∃ (T : Set (Sample A.n × TreeVolume.Times t.q))
      (Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))),
      MeasurableSet T ∧ T ⊆ U ∧ (∀ i, MeasurableSet (Z i)) ∧
      (∀ᵐ p ∂μ.prod volume, p ∈ U → p ∈ T) ∧
      (∀ p ∈ T, ∀ z, c z = c (film X t h p) → z ∈ ⋃ i, Z i) ∧
      ∀ i, ∀ z ∈ Z i, ∃ p ∈ S i, c (film X t h p) = c z := by
  intro S U c μ
  obtain ⟨σ,b⟩ := w.read
  have m : Measurable (film X t h) :=
    imageB (b.comp measurable_fst) (decode t) (moves t) (fromPin t h) t.x ∅
      (measurable_const (a:=fun _ : H.verts => (0:ℝ))) measurable_snd
  have mc : Measurable c := code_meas ..
  have mk : ∀ i, MeasurableSet (S i) := captureB w t d h u
  have mu : MeasurableSet U := MeasurableSet.iUnion mk
  have : BorelSpace (Ed t.q → PhasePoint) := inferInstance
  have : BorelSpace (Ed t.q → Cell) := inferInstance
  have : BorelSpace ((Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (TreeVolume.Times t.q × PhasePoint × (Ed t.q → PhasePoint) ×
      (Ed t.q → Cell)) := Prod.borelSpace
  choose K mk' sub ae using fun i => project_core (μ.prod volume) (mk i) (mc.comp m)
  refine ⟨U ∩ (c ∘ film X t h) ⁻¹' (⋃ i, K i),fun i => c ⁻¹' K i,
    mu.inter ((MeasurableSet.iUnion mk').preimage (mc.comp m)),inter_subset_left,
    fun i => (mk' i).preimage mc,?_,?_,fun i z hz => sub i hz⟩
  · filter_upwards [ae_all_iff.mpr ae] with p y
    intro hp
    obtain ⟨i,q⟩ := mem_iUnion.mp hp
    exact ⟨hp,mem_iUnion.mpr ⟨i,y i q⟩⟩
  intro p hp z e
  rw [←preimage_iUnion]
  change c z ∈ ⋃ i, K i
  rw [e]
  exact hp.2

end
end NewtonI.Singles

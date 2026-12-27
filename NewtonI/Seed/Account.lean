import NewtonI.Seed.Bid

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
variable {y : Sample A.n} {U : Set (Pins.Times A.n)} {b : ℝ≥0∞}
variable {r : Bid A t.q} {tm : Timer t}

def photo (X : Sample A.n → Trial A) (tm : Timer t)
    (direct : Set (Ed t.q)) (p : Sample A.n × TreeVolume.Times t.q) :=
  imageAt (X p.1) t.turn t.origin direct p.2 (layout tm p.2)

def spend (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  ∫⁻ y, ticket X E ch Mp t d r y ∂priorLaw A

variable (w : Population X E ch Mp C₀ C a)
include w

lemma photoB (tm : Timer t) (direct : Set (Ed t.q)) : Measurable (photo X tm direct) := by
  obtain ⟨σ,b⟩ := w.read
  exact imageB (b.comp measurable_fst) (decode t) t.q.order.moves t.turn t.origin direct
    tm.meas measurable_snd

lemma core (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) (tm : Timer t) (direct : Set (Ed t.q)) :
    let S := region X E ch Mp t d r
    let c := FirstEquality.code t.q (rad H (rate bg t.cut))
    let μ := Descent.samples A.D.B (Fin A.n)
    ∃ T Z, MeasurableSet T ∧ T ⊆ S ∧ MeasurableSet Z ∧
      (∀ᵐ p ∂μ.prod volume, p ∈ S → p ∈ T) ∧
      (∀ p ∈ T, ∀ z, c z = c (photo X tm direct p) → z ∈ Z) ∧
      ∀ z ∈ Z, ∃ p ∈ S, c (photo X tm direct p) = c z := by
  intro S c μ
  have mc : Measurable c := code_meas ..
  have m := regionB w t d r
  have b := mc.comp (photoB w tm direct)
  have : BorelSpace (Ed t.q → PhasePoint) := inferInstance
  have : BorelSpace (Ed t.q → Cell) := inferInstance
  have : BorelSpace ((Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed t.q → PhasePoint) × (Ed t.q → Cell)) := Prod.borelSpace
  have : BorelSpace (TreeVolume.Times t.q × PhasePoint × (Ed t.q → PhasePoint) ×
      (Ed t.q → Cell)) := Prod.borelSpace
  obtain ⟨K,mk,sub,ae⟩ := project_core (μ.prod volume) m b
  refine ⟨S ∩ (c ∘ photo X tm direct) ⁻¹' K,c ⁻¹' K,m.inter (mk.preimage b),inter_subset_left,
    mk.preimage mc,?_,?_,fun z h => sub h⟩
  · filter_upwards [ae] with p h using fun y => ⟨y,h y⟩
  intro p hp z e
  change c z ∈ K
  rw [e]
  exact hp.2

lemma account {T : Set (Sample A.n × TreeVolume.Times t.q)}
    (ae : ∀ᵐ p ∂(priorLaw A).prod volume, p ∈ region X E ch Mp t d r → p ∈ T) :
    spend X E ch Mp t d r ≤ ENNReal.ofReal (rent t) *
      Tree.pay (A:=A) (fun y => treeSignal (X y) t.q) T r.value := by
  unfold spend ticket Tree.pay
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ae] with y h
  apply lintegral_mono_ae
  filter_upwards [(law_ac (X y) t.q).ae_le h] with v m
  by_cases e : (y,v) ∈ region X E ch Mp t d r
  · rw [indicator_of_mem e,indicator_of_mem (m e)]
  rw [indicator_of_notMem e]
  exact bot_le

end
end NewtonI.Seed



import NewtonI.Seed.Projection
import NewtonI.Plain.Sections
import NewtonI.Plain.Account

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

/-- A Borel restriction and price on the retained clocks. -/
structure Bid (A : Cover.Family) {H : Full A.n} (q : Branch H) where
  gate : Set (Sample A.n × TreeVolume.Times q)
  value : Sample A.n × TreeVolume.Times q → ℝ≥0∞
  gateB : MeasurableSet gate
  valueB : Measurable value

def region (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  {z : Sample A.n × TreeVolume.Times t.q | z.1 ∈ E ∧ Window (X z.1) ch Mp t d z.2 ∧ z ∈ r.gate}

def ticket (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) (y : Sample A.n) :=
  ENNReal.ofReal (rent t) * ∫⁻ v, (region X E ch Mp t d r).indicator r.value (y,v) ∂law (X y) t.q

def Covers (P : Trial A) (t : Pass bg h₀ H) (r : Bid A t.q) (y : Sample A.n)
    (U : Set (Pins.Times A.n)) (b : ℝ≥0∞) :=
  ∀ v, part P t U b v ≠ 0 → (y,v) ∈ r.gate ∧ part P t U b v ≤ r.value (y,v)

lemma Agrees.buy (s : Stop.Usable (X y) ch C₀ C) (inE : y ∈ E)
    (m : H ∈ retained (X y) ch (subgraph t))
    (a : Agrees (X y) t) (f : Soft (X y) t) {pr : (X y).Prescribed Mp}
    {r : Bid A t.q} (c : Covers (X y) t r y (timesOf (X y) bg ch.B (decode t) pr) b) :
    ∃ d : Badge A t, loadCost (X y) bg err (subgraph t) H (timesOf (X y) bg ch.B (decode t) pr) b ≤
      ticket X E ch Mp t d r y := by
  have p := a.play s.toPrefixOK f
  obtain ⟨d,w⟩ := book_exists p s.toPrefixOK a.2.2
  refine ⟨d,(a.fixed s.toPrefixOK (timesOf_meas ..) b).trans (mul_le_mul_right ?_ _)⟩
  apply lintegral_mono
  intro v
  by_cases h : part (X y) t (timesOf (X y) bg ch.B (decode t) pr) b v = 0
  · exact h.le.trans bot_le
  obtain ⟨k,z⟩ := c v h
  obtain ⟨u,hu,rfl⟩ := part_live h
  exact z.trans (le_of_eq (indicator_of_mem (s:=region X E ch Mp t d r)
    ⟨inE,project_in s.stop m p a.2.2 w hu,k⟩ r.value).symm)

variable (w : Population X E ch Mp C₀ C a)
include w

lemma regionB (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :
    MeasurableSet (region X E ch Mp t d r) := by
  obtain ⟨σ,z⟩ := w.read
  exact (w.meas.preimage measurable_fst).inter
    (MeasurableSet.inter (windowB (z.comp measurable_fst) ch Mp t d measurable_snd) r.gateB)

lemma ticketB (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :
    Measurable (ticket X E ch Mp t d r) := by
  have m := r.valueB.indicator (regionB w t d r)
  obtain ⟨σ,z⟩ := w.read
  unfold ticket law
  have e (y : Sample A.n) := signal_integral (treeSignal (X y) t.q)
    (m.comp (measurable_const (a:=y) |>.prodMk measurable_id))
  simp only [Function.comp_def,id_eq] at e
  simp_rw [e]
  exact measurable_const.mul (Measurable.lintegral_prod_right ((treeB z t.q).mul m))

end
end NewtonI.Seed

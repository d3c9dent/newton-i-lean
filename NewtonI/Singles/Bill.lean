import NewtonI.Singles.Zone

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

def mass (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :=
  Measure.pi (fun j => (clocks P t.q h u j).law)
    {v | Zone P ch Mp t d h u v}

def premium (bg : Physical.Background) (err : ℝ) {n : ℕ} (u : Levels n) (g : ℕ) :=
  ENNReal.ofReal ((n:ℝ) ^ (-bonus bg err u + alpha bg * ((g:ℝ)-baseRank u)))

def due (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :=
  premium bg err u g * tariff bg t * mass P ch Mp t d h u

lemma massB (b : Stop.Known R q₀ σ) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :
    Measurable fun x => mass (R x) ch Mp t d h u := by
  let T := TreeVolume.Times t.q
  let Z := {p : Y × T | Zone (R p.1) ch Mp t d h u p.2}
  have mz : MeasurableSet Z := zoneB (b.comp measurable_fst) ch Mp t d h u measurable_snd
  let f : Y × T → ℝ≥0∞ := fun p => ∏ i, (clocks (R p.1) t.q h u i).rate (p.2 i)
  have eq : (fun x => mass (R x) ch Mp t d h u) =
      fun x => ∫⁻ v : T, Z.indicator f (x,v) := by
    funext x
    let U := clocks (R x) t.q h u
    have a : MeasurableSet (Prod.mk x ⁻¹' Z) :=
      mz.preimage (measurable_const.prodMk measurable_id)
    change Measure.pi (fun i => (U i).law) (Prod.mk x ⁻¹' Z) = _
    rw [tensor_signal U,withDensity_apply _ a,← lintegral_indicator a]
    apply lintegral_congr
    intro v
    rfl
  rw [eq]
  exact Measurable.lintegral_prod_right ((clocksB b t.q h u).indicator mz)

lemma dueB (b : Stop.Known R q₀ σ) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) :
    Measurable fun x => due (R x) ch Mp t d h u :=
  measurable_const.mul (massB b ch Mp t d h u)

end
end NewtonI.Singles

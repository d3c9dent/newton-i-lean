import NewtonI.Plain.Law
import NewtonI.Plain.Mass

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

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}

open Pair Weights Passage
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma massB (ch : FixedChoice bg err h₀) (Mp : ℕ) (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) :
    Measurable fun x => clockMass (R x) ch Mp D₀ f₀ t d := by
  let T := TreeVolume.Times t.q
  let Z := {p : X × T | Region (R p.1) ch Mp D₀ f₀ t d p.2}
  have mz : MeasurableSet Z := regionB (b.comp measurable_fst) ch Mp D₀ f₀ t d measurable_snd
  let f : X × T → ℝ≥0∞ := fun p => ∏ i, (treeSignal (R p.1) t.q i).rate (p.2 i)
  have eq : (fun x => clockMass (R x) ch Mp D₀ f₀ t d) =
      fun x => ∫⁻ v : T, Z.indicator f (x,v) := by
    funext x
    let U := treeSignal (R x) t.q
    have a : MeasurableSet (Prod.mk x ⁻¹' Z) :=
      mz.preimage (measurable_const.prodMk measurable_id)
    have e : Measure.pi (fun i => (U i).law) =
        volume.withDensity (fun v : T => ∏ i, (U i).rate (v i)) :=
      density_pi (fun _ => volume) (fun i => (U i).rate) (fun i => (U i).meas) (fun i => (U i).fin)
    change Measure.pi (fun i => (U i).law) (Prod.mk x ⁻¹' Z) = _
    rw [e,withDensity_apply _ a,← lintegral_indicator a]
    apply lintegral_congr
    intro v
    rfl
  rw [eq]
  exact Measurable.lintegral_prod_right ((treeB b t.q).indicator mz)

lemma invoiceB (ch : FixedChoice bg err h₀) (Mp : ℕ) (D₀ : Full A.n) (f₀ : ℕ → ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) :
    Measurable fun x => invoice (R x) ch Mp D₀ f₀ t d :=
  measurable_const.mul (massB b ch Mp D₀ f₀ t d)

end
end NewtonI.Plain

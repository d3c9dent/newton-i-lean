import NewtonI.Singles.Dates
import NewtonI.Singles.Project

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
lemma in_zone (s : P.Stopped) (f : Hit P ch e u)
    (w : H ∈ Pins.underlying (Good P bg h₀ ch.c ch.B (dimer e) (tiltFloor P bg)))
    (r : Script P bg (decode t) (moves t)) (a : t.F = marks P bg H)
    (b : P.PinFacts bg (decode t).i)
    (k : Records P bg (decode t) (book t d)) (hh : h.val ∈ t.q.order.forest.edgeSet)
    (l : TreeVolume.label t.q h = key e)
    {v : Pins.Times A.n} (y : v ∈ dates P bg Mp ch.B (decode t) e u) :
    Zone P ch Mp t d h u (project t.q v) := by
  have eq : physicalEdge P t.q h = e := by
    rw [physicalEdge,l];simp only [Trial.label,edge_key]
  have z : Gate P t.q h (df bg err) u := by
    cases u with
    | none => change P.P.tiny (physicalEdge P t.q h);rw [eq];exact f.1
    | some j => change DepthBand P _ _ _;rw [eq];exact f
  have c := at_dates s f r.valid b y
  refine ⟨⟨by rw [eq];exact w,r,a,k,on_tree (frameOf t) r.valid c y.2.2,?_,?_,?_⟩,hh,z⟩
  · exact mem_feasible _ _ _ ((time_transfer t.span P.P.sample v).trans y.2.1)
  · exact strong_at s f b y t.span
  exact fun i => (y.1 _ (mem_label t.span i)).2

lemma to_mass (s : P.Stopped) (f : Hit P ch e u) (w : TreeVolume.label t.q h = key e)
    {Z : Set (Pins.Times A.n)} (r : ∀ v ∈ Z, Zone P ch Mp t d h u (project t.q v)) :
    ENNReal.ofReal ((Pins.timeProduct (fullLaw P e u) H).real Z) ≤
      ENNReal.ofReal (∏ j ∈ omitted t.q, P.eventW j) *
        (ENNReal.ofReal (P.G.w e) * mass P ch Mp t d h u) := by
  let L := {v | Zone P ch Mp t d h u v}
  have fm := f.finite s
  have y := measure_mono (μ:=Pins.timeProduct (fullLaw P e u) H) (show Z ⊆ project t.q ⁻¹' L from r)
  have k := y.trans (Measure.le_map_apply (project_meas t.q).aemeasurable L)
  rw [mapped s f w,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at k
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact k

end
end NewtonI.Singles


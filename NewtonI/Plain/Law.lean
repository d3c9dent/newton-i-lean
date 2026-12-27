import NewtonI.Plain.Region
import NewtonI.Tree.Density
import CoulombR3.Section3.PlainSections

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
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {s : Settings} {α₀ : Arc.Parameters}

lemma rate_law {e : Edge A.n} {D : ∀ x, Weights.Density (R x).P.s ((R x).G.path e).d}
    (b : Stop.Known R s α₀)
    (mi : Measurable (fun x => (D x).init))
    (mf : Measurable (fun p : X × ℝ => (D p.1).f ((R p.1).liveTime p.2))) :
    Measurable fun p : X × ℝ => (pulseSignal (D p.1)).rate p.2 := by
  let a := {p : X × ℝ | p.2 ∈ Icc (-((R p.1).G.path e).d) 0}
  let c := {p : X × ℝ | p.2 ∈ Ioc 0 (R p.1).P.s}
  have ma : MeasurableSet a :=
    (measurableSet_le ((b.delay e).comp measurable_fst).neg measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have mc : MeasurableSet c := (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd (b.clock.comp measurable_fst))
  convert (((mi.div (b.delay e)).ennreal_ofReal.comp measurable_fst).indicator ma).add
    (mf.ennreal_ofReal.indicator mc) using 1
  funext p
  change timeRate _ _ _ _ _ = _
  simp only [timeRate,Pi.add_apply,indicator,a,c,mem_ofPred_eq,comp_apply, Pi.div_apply]
  split_ifs with m t t <;>
    first | rfl | rw [(R p.1).live_eq (Ioc_subset_Icc_self t)]

variable (b : Stop.Known R s α₀)
include b

lemma actualB (e : Edge A.n) :
    Measurable fun p : X × ℝ => (actualSignal (R p.1) e).rate p.2 := by
  have w := b.comp (measurable_fst (β:=ℝ))
  have j := w.live measurable_snd
  have l (p : X × ℝ) := (R p.1).liveTime_mem p.2
  exact rate_law (e:=e) (D:=fun x => ((R x).G.extra e).ω) b
    ((b.multiplier e).mul ((b.start e).div (b.normalization e)))
    (((w.multiplier e).mul (w.rawRate e j l)).add
      (((w.profile e j l).mul (w.dBase e j l)).div (w.normalization e)))

lemma by_label (e : PairId A.n) :
    Measurable fun p : X × ℝ => (actualSignal (R p.1) ((R p.1).label e)).rate p.2 := by
  rcases isEmpty_or_nonempty X with h|h
  · exact measurable_of_empty _
  let z := Classical.choice h
  have he (x : X) : (R x).label e = (R z).label e := rfl
  simp_rw [he]
  exact actualB b _

omit b in
lemma multiplied {I : Type} [Fintype I] (U : X → I → Tree.Signal)
    (m : ∀ i, Measurable fun p : X × ℝ => (U p.1 i).rate p.2) :
    Measurable fun p : X × (I → ℝ) => ∏ i, (U p.1 i).rate (p.2 i) :=
  Finset.measurable_prod _ (fun i _ => (m i).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

lemma treeB (q : Branch H) :
    Measurable fun p : X × TreeVolume.Times q =>
      ∏ i, (treeSignal (R p.1) q i).rate (p.2 i) :=
  multiplied (fun x => treeSignal (R x) q) (fun i => by_label b (TreeVolume.label q i))

end
end NewtonI.Plain

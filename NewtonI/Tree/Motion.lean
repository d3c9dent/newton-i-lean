import NewtonI.Tree.Slice

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {n : ℕ}
abbrev Sample (n : ℕ) := CoulombR3.Section2.Particles.State n

def visit (r : Sample n × ℝ) := evolve (max r.2 0) r.1

lemma visit_open (hn : 0 < n) :
    IsOpen {r : Sample n × ℝ | r.1 ∈ domain (max r.2 0)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have a := (lifetime_gt_iff hn (le_max_right r.2 0)).mpr hr
  unfold lifetime at a
  obtain ⟨t,ht⟩ := lt_iSup_iff.mp a
  have tt : max r.2 0 < t.val := lt_of_not_ge (fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h))
  filter_upwards [(continuous_fst.continuousAt (x:=r)).preimage_mem_nhds
      ((open_domain hn t.property.1).mem_nhds t.property.2),
    (continuous_snd.max continuous_const).continuousAt.eventually (gt_mem_nhds tt)]
      with z a b
  exact ⟨a.choose,a.choose_spec.mono b.le⟩

lemma visit_cont (hn : 0 < n) {r : Sample n × ℝ} (hr : r.1 ∈ domain (max r.2 0)) :
    ContinuousAt visit r := by
  have a := (lifetime_gt_iff hn (le_max_right r.2 0)).mpr hr
  unfold lifetime at a
  obtain ⟨t,ht⟩ := lt_iSup_iff.mp a
  have tt : max r.2 0 < t.val := lt_of_not_ge (fun h => ht.not_ge (ENNReal.ofReal_le_ofReal h))
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  let z : Sample n × ℝ → Orbit.Seg t := fun y =>
    ⟨min (max y.2 0) t,le_min (le_max_right ..) t.property.1,min_le_right ..⟩
  have cz : Continuous z := Continuous.subtype_mk (by fun_prop) _
  have ct := (NewtonI.Coordinates.smooth_track t.property.1 nn t.property.2).1.continuousAt
  have cg : ContinuousAt (fun y : Sample n × ℝ => NewtonI.Coordinates.track t y.1 (z y)) r :=
    (ct.comp continuous_fst.continuousAt).eval cz.continuousAt
  apply cg.congr
  filter_upwards [(continuous_fst.continuousAt (x:=r)).preimage_mem_nhds
      ((open_domain hn t.property.1).mem_nhds t.property.2),
    (continuous_snd.max continuous_const).continuousAt.eventually (gt_mem_nhds tt)]
      with y a b
  rw [NewtonI.Coordinates.track_apply nn a]
  change evolve (min (max y.2 0) t.val) y.1 = visit y
  rw [min_eq_left b.le]; rfl

theorem visit_meas (hn : 0 < n) : Measurable (visit (n:=n)) := by
  let U := {r : Sample n × ℝ | r.1 ∈ domain (max r.2 0)}
  have cont : ContinuousOn visit U := fun _ h => (visit_cont hn h).continuousWithinAt
  have eq : U.indicator visit = visit := by
    ext1 x
    by_cases h : x ∈ U
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    change x.1 ∉ domain (max x.2 0) at h
    simp [visit,evolve,h]
  rw [← eq]
  exact cont.measurable_piecewise continuousOn_const (visit_open hn).measurableSet

lemma visit_real (P : Trial A) {t : ℝ} (h : t ≤ P.P.s) :
    visit (P.P.x,t) = P.P.z (max t 0) :=
  P.P.regular.evolve_eq P.P.size ⟨le_max_right ..,max_le h P.P.origin⟩
end
end NewtonI.Tree


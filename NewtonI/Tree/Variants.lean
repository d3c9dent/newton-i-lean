import NewtonI.Tree.Density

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

variable {G B : ℝ}
open Restoration (castPin)
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {e : Edge A.n}

def newSignal (P : Trial A) (s : P.Stopped) (hd : P.deep e) : Signal where
  rate := (P.traverse s hd).indicator (fun _ => ENNReal.ofReal (P.newtimeDensity s hd))
  meas := measurable_const.indicator (P.traverse_meas s hd)
  fin t := by unfold Set.indicator; split <;> finiteness

lemma new_law (s : P.Stopped) (hd : P.deep e) :
    (newSignal P s hd).law = P.newtimeMeasure s hd := by
  simp only [Signal.law,newSignal,withDensity_indicator (P.traverse_meas s hd),withDensity_const]
  rfl

def alternative (P : Trial A) (s : P.Stopped) (hd : P.deep e) (q : Branch H) (j : Ed q) :=
  if TreeVolume.label q j = Timing.key e then
    scaleSignal (ENNReal.ofReal (P.G.w e)) ENNReal.ofReal_ne_top (newSignal P s hd)
  else treeSignal P q j

lemma alternative_law (s : P.Stopped) (hd : P.deep e) (q : Branch H) (j : Ed q) :
    (alternative P s hd q j).law = P.targetFamily s hd (TreeVolume.label q j) := by
  unfold alternative Trial.targetFamily
  split
  · rw [scale_law,new_law]; rfl
  exact tree_law P q j

def normSignal (P : Trial A) (q : Branch H) (j : Ed q) :=
  scaleSignal (ENNReal.ofReal (P.eventW (TreeVolume.label q j))⁻¹) ENNReal.ofReal_ne_top
    (treeSignal P q j)

lemma norm_law (P : Trial A) (q : Branch H) (j : Ed q) :
    (normSignal P q j).law = ENNReal.ofReal (P.eventW (TreeVolume.label q j))⁻¹ •
      P.eventμ (TreeVolume.label q j) := by
  rw [normSignal,scale_law,tree_law]

def atPin (o : Orientation q) (e : Ed q) (a : Sample A.n × Times q) : RoughPin :=
  (a.2 e,castPin (a.2 e) (visit (a.1,a.2 e) (o.child e) - visit (a.1,a.2 e) (o.father e)))

lemma atPin_meas (n : 0 < A.n) (o : Orientation q) (e : Ed q) : Measurable (atPin o e) := by
  have t : Measurable (fun a : Sample A.n × Times q => a.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have a := (visit_meas n).comp (measurable_fst.prodMk t)
  have b (i : H.verts) := (measurable_pi_apply i.val).comp a
  have c := (b (o.child e)).sub (b (o.father e))
  exact t.prodMk (((measurable_fst.comp c).add ((t.min measurable_const).smul
    (measurable_snd.comp c))).prodMk (measurable_snd.comp c))

lemma atPin_real (a : Ready P ch Mp C₀ p l (pad q v) t₀) (b : Frame p q) (o : Orientation q)
    (e : Ed q) : atPin o e (P.P.x,v) = (v e,actual o v P e) := by
  have m := (a.atTime.span (TreeVolume.label q e)
    (embed_mem_edgeSet (edgeSet_mono b.within e.property))).2
  rw [pad_at] at m
  have w : visit (P.P.x,v e) = P.P.z (max (v e) 0) := visit_real P m
  simp only [atPin,w,actual,Restore.segment]
end
end NewtonI.Tree

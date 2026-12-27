import NewtonI.Singles.Reverse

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

def density (P : Trial A) (e : Edge A.n) :=
  P.newtimeScale e / (1/(2*((6+2*A.H)*(2*A.M))) * P.G.p e)

def replacement (P : Trial A) (e : Edge A.n) : Tree.Signal where
  rate := (Icc (beginAt P e) (P.G.τ e)).indicator (fun _ => ENNReal.ofReal (density P e))
  meas := measurable_const.indicator measurableSet_Icc
  fin _ := by unfold Set.indicator; split <;> finiteness

lemma replacement_eq (s : P.Stopped) (d : P.deep e) :
    replacement P e = newSignal P s d := by
  unfold replacement
  simp only [begin_eq s d]
  rfl

def clocks (P : Trial A) (q : Branch H) (i : Ed q) (u : Levels A.n) (j : Ed q) :=
  if j = i then match u with
    | none => normSignal P q j
    | some _ => replacement P (physicalEdge P q j)
  else treeSignal P q j

def Gate (P : Trial A) (q : Branch H) (i : Ed q) (δ : ℝ) : Levels A.n → Prop
  | none => P.P.tiny (physicalEdge P q i)
  | some j => DepthBand P (physicalEdge P q i) (dyad j) δ

lemma gate_signal (s : P.Stopped) {u : Levels A.n} (h : Gate P q i δ u)
    (f : i.val ∈ q.order.forest.edgeSet) :
    (mode u).At P s q i δ (clocks P q i u i) := by
  simp only [clocks,ite_true,eq_self]
  cases u with
  | none => exact ⟨h,rfl⟩
  | some j => exact ⟨f,h,replacement_eq s (DepthBand.deep h)⟩

variable {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings} (b : Stop.Known R q₀ σ)
include b

lemma replaceB (e : Edge A.n) :
    Measurable fun p : Y × ℝ => (replacement (R p.1) e).rate p.2 := by
  have w := b.comp (measurable_fst (β:=ℝ))
  have m : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (beginAt (R p.1) e) ((R p.1).G.τ e)} :=
    (measurableSet_le (beginB w e) measurable_snd).inter (measurableSet_le measurable_snd (w.minimumTime e))
  have z : Measurable fun p : Y × ℝ => ENNReal.ofReal (density (R p.1) e) :=
    (((measurable_const (a:=(A.n:ℝ))).mul (w.least e)).pow_const (-(1:ℝ)/2) |>.div
      (measurable_const.mul (w.least e))).ennreal_ofReal
  convert z.indicator m using 1
  funext p
  simp only [replacement,indicator,mem_ofPred_eq]

lemma clocksB (q : Branch H) (i : Ed q) (u : Levels A.n) :
    Measurable fun p : Y × TreeVolume.Times q =>
      ∏ j, (clocks (R p.1) q i u j).rate (p.2 j) := by
  apply multiplied (fun y => clocks (R y) q i u)
  intro j
  by_cases h : j = i
  · subst j
    rcases isEmpty_or_nonempty Y with l|l
    · exact measurable_of_empty _
    let e := physicalEdge (R (Classical.choice l)) q i
    have he (x : Y) : physicalEdge (R x) q i = e := rfl
    cases u with
    | none =>
      simp only [clocks,ite_true,eq_self,normSignal,scaleSignal]
      exact (((b.weight e).inv.ennreal_ofReal.comp measurable_fst).mul (by_label b _))
    | some j =>
      simp only [clocks,ite_true,eq_self,he]
      exact replaceB b e
  · simp only [clocks,h,ite_false]
    exact by_label b _

end
end NewtonI.Singles


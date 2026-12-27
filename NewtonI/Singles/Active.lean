import NewtonI.Singles.Select
import NewtonI.Single.Paper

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

def fromPin (t : Entry bg h₀ g H) (h : Ed t.q) : Orientation t.q :=
  (orient t.tree (t.turn.father h)).choose

lemma fromPin_away (t : Entry bg h₀ g H) (h : Ed t.q) :
    Away (fromPin t h) ((fromPin t h).father h) := by
  let o := fromPin t h
  have a : Away o (t.turn.father h) := (orient t.tree (t.turn.father h)).choose_spec
  have e : o.father h = t.turn.father h := by
    rcases Sym2.eq_iff.mp ((o.names h).symm.trans (t.turn.names h)) with s|s
    · exact s.2
    · have w := a h
      rw [s.1,dist_self] at w
      exact (Nat.not_lt_zero _ w).elim
  exact e.symm ▸ a

abbrev Pattern {n : ℕ} {H : Full n} (q : Branch H) := Finset (Ed q)

def Active (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n)
    (r : Pattern t.q) (x : TreeVolume.Times t.q) : Prop :=
  Zone P ch Mp t d h u x ∧ Coarse.Marks P (fromPin t h) r ∧
    0 < ∏ j, (clocks P t.q h u j).rate (x j)

lemma Active.spec {r : Pattern t.q} (a : Active P ch Mp t d h u r x) (s : P.Stopped) :
    Coarse.Single.Spec P h (mode u) (df bg err) x := by
  obtain ⟨z,_,v⟩ := a
  cases u with
  | none => exact z.check
  | some j =>
    have b : DepthBand P (physicalEdge P t.q h) (dyad j) (df bg err) := z.check
    refine ⟨z.inside,s,b,?_⟩
    by_contra k
    have e : (clocks P t.q h (some j) h).rate (x h) = 0 := by
      simp only [clocks,ite_true,eq_self,replacement_eq s b.deep,newSignal,indicator_of_notMem k]
    exact v.ne' (Finset.prod_eq_zero (Finset.mem_univ h) e)

lemma flagsB (b : Stop.Known R q₀ σ) (o : Orientation q) (r : Pattern q) :
    Known (fun x => Coarse.Marks (R x) o r) := by
  rcases isEmpty_or_nonempty Y with k|k
  · unfold Known; simp [Set.eq_empty_of_isEmpty]
  apply Known.all
  intro i
  let e := physicalEdge (R (Classical.choice k)) q i
  apply (Known.const (i ∈ r)).iff
  exact (Known.lt (measurable_const (a:=Coarse.threshold A.n)) (b.weight e)).congr
    (fun x => by
      change Coarse.threshold (R x).N < (R x).G.w (physicalEdge (R x) q i) ↔ _
      rw [Coarse.physicalW (R x) o];rfl)

def capture (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) (r : Pattern t.q) :=
  {y : Sample A.n × TreeVolume.Times t.q | y.1 ∈ E ∧ Active (X y.1) ch Mp t d h u r y.2}

lemma captureB (w : Population X E ch Mp C₀ C a) (t : Entry bg h₀ g H) (d : Badge A t)
    (h : Ed t.q) (u : Levels A.n) (r : Pattern t.q) :
    MeasurableSet (capture X E ch Mp t d h u r) := by
  obtain ⟨_,b⟩ := w.read
  have l := b.comp (measurable_fst (β:=TreeVolume.Times t.q))
  have valid : Known (fun y : Sample A.n × TreeVolume.Times t.q =>
      0 < ∏ j, (clocks (X y.1) t.q h u j).rate (y.2 j)) :=
    measurableSet_lt measurable_const (clocksB b t.q h u)
  exact (w.meas.preimage measurable_fst).inter
    ((zoneB l ch Mp t d h u measurable_snd).both
      ((flagsB l (fromPin t h) r).both valid))

end
end NewtonI.Singles

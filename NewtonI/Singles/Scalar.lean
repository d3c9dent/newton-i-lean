import NewtonI.Singles.Map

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

lemma scalar {N a b c r B w C : ℝ} {u v : ℝ≥0∞} (hn : 0 < N)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (h : c*B ≤ r) (m : u ≤ ENNReal.ofReal B * (ENNReal.ofReal w * v)) :
    ENNReal.ofReal (C * (N^a * c)) * u ≤
      ENNReal.ofReal (N^b*w) * (ENNReal.ofReal (N^(-b+a)) * ENNReal.ofReal (C*r) * v) := by
  calc
    _ ≤ ENNReal.ofReal (C * (N^a * c)) * (ENNReal.ofReal B * (ENNReal.ofReal w * v)) :=
      mul_le_mul_right m _
    _ = ENNReal.ofReal ((C*(N^a*c))*B*w) * v := by
      rw [←mul_assoc,←mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ C*(N^a*c)*B),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C*(N^a*c))]
    _ ≤ ENNReal.ofReal (N^b*w*(N^(-b+a)*(C*r))) * v := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_add hn,Real.rpow_neg hn.le]
      have z := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*w)
      field_simp
      linarith
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ N^b*w),
      ENNReal.ofReal_mul (by positivity : 0 ≤ N^(-b+a))];ac_rfl

abbrev entryCost (P : Trial A) (bg : Physical.Background) (h₀ : 0 < err)
    (Mp : ℕ) (B : ℝ) (e : Edge A.n) (u : Levels A.n) (p : PinLedger.Plan H) :=
  Pins.retainedCost (P.marked (nu bg)) (tilt P bg h₀ e) (P.N^zeta bg) P.eventW H *
  (Pins.timeProduct (fullLaw P e u) H).real (dates P bg Mp B p e u)

def normal (P : Trial A) (bg : Physical.Background) (err : ℝ) (e : Edge A.n) (u : Levels A.n) :=
  P.N^(bonus bg err u)*P.G.w e

lemma converted (s : P.Stopped) (v : Hit P ch e u) (ok : PrefixOK P ch C₀)
    (r : Script P bg (decode t) (moves t)) (w : TreeVolume.label t.q h = key e)
    (hg : Pins.rankH (P.marked (nu bg)) H = g)
    (z : ∀ x ∈ dates P bg Mp ch.B (decode t) e u, Zone P ch Mp t d h u (project t.q x)) :
    ENNReal.ofReal (entryCost P bg h₀ Mp ch.B e u (decode t)) ≤
      ENNReal.ofReal (normal P bg err e u) * due P ch Mp t d h u := by
  have cp := capFactor_pos (P.N^zeta bg) P.eventW H
  unfold entryCost Pins.retainedCost Pins.outerWeight
  rw [hg,tilt,v.rank ok,tilt29,ENNReal.ofReal_mul (by have := P.nn; positivity)]
  exact scalar P.nn cp.le (by positivity) (P.G.ww e).le
    (Finset.prod_nonneg fun j _ => (P.event_pos j).le)
    (Count.l_chordfactor r (frameOf t)).2 (to_mass s v w z)

end
end NewtonI.Singles


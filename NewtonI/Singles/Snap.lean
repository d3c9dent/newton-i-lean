import NewtonI.Singles.Account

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
variable {D₀ : Full A.n} {f₀ : ℕ → ℝ} {s : ℝ}

lemma identifies (o : Orientation t.q) {v : TreeVolume.Times t.q} (u : Region P ch Mp D₀ f₀ t d v)
    (k : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    {y : Phases (Ed t.q) × PhasePoint} :
    FirstEquality.code t.q s (pack v y) =
      FirstEquality.code t.q s (imageAt P o t.x ∅ v (plainLayout t v)) ↔
      MatchesPins o t.x ∅ v (plainLayout t v) s P y := by
  have r := u.ready k c
  apply identify_at (frameOf t) u.script.play (fun i => (r.fits r i).trans (min_le_left ..))
  intro i
  exact ⟨le_max_right ..,max_le (u.clock.span i).2 P.P.origin⟩

lemma observed (o : Orientation t.q) {v : TreeVolume.Times t.q} (u : Region P ch Mp D₀ f₀ t d v)
    (s : Stop.Usable P ch C₀ C) (c : Tuned bg ch Mp C₀ A.n)
    {d₀ : ℝ} (z : Restore.Band bg d₀) (bk : P.P.a.a = a)
    {f : ℝ≥0∞} {g₀ : TreeVolume.Config (Ed t.q) → ℝ≥0∞}
    (dom : ∀ y, MatchesPins o t.x ∅ v
      (lay (decode t) (moves t) t.q v (fun _ => 0)) (rad H d₀) P y → f ≤ g₀ (pack v y)) :
    Observed P ch Mp C₀ (Stop.armPower ch.c) C (decode t) (moves t) (book t d)
      o t.x ∅ v (fun _ => 0) a d₀ f g₀ := by
  have r := u.ready s c
  refine ⟨⟨r,u.stamp,fun _ => u.script.covered,fun _ => s.bulk⟩,bk,fun _ h => False.elim h,?_,dom⟩
  intro i hi
  exact edgeException_speed P _ (bridge_not_fast (schemeOf (t:=t) z) r o hi) (u.good i)

structure Snap (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a δ : ℝ)
    (t : Entry bg h₀ g H) (d : Badge A t) (h : Ed t.q) (u : Levels A.n) (r : Pattern t.q)
    (z : TreeVolume.Config (Ed t.q)) : Prop where
  us : Stop.Usable P ch C₀ C
  flag : Active P ch Mp t d h u r (observedTimes z.1)
  seen : Coarse.Sampled P ch Mp C₀ (decode t) (moves t) (fromPin t h) t.x ∅ a δ z.1 z.2
    (dial t z.1) (fun _ => 0)

variable {r : Pattern t.q} {z : TreeVolume.Config (Ed t.q)}

lemma Snap.root (r : Snap P ch Mp C₀ C a δ t d h u r z)
    (cal : Calibrated ch Mp C₀ a A.n) (m : Physical.Matches bg A A.n) :
    z.2 ∈ box bg h₀ C₀ A.n := by
  let w := r.seen.ready
  have e : z.2 = P.P.z (dial t z.1) t.x := r.seen.eq.root
  rw [e]
  obtain ⟨u,v⟩ := rootrange r.us.toPrefixOK m cal.cut (observe_light cal.speed r.us.toPrefixOK)
    (show dial t z.1 ∈ P.P.J from
      ⟨le_max_right ..,((w.fits w) t.x).trans (min_le_left ..)⟩) t.x
  refine ⟨Metric.mem_closedBall.mpr ?_,Metric.mem_closedBall.mpr ?_⟩
  · rw [dist_zero_right]
    exact u.trans (le_abs_self _)
  · rw [dist_zero_right]
    exact v.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg P.nn.le _))

end
end NewtonI.Singles



import NewtonI.Plain.Events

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
  {s : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}
variable (b : Stop.Known R s α₀)
include b

lemma spanTime (e : Edge A.n) (m : Measurable τ) :
    Known fun x => τ x ∈ edgeSupport (R x) e :=
  (Known.le (b.delay e).neg m).both (Known.le m b.clock)

lemma pointB (e : Edge A.n) (u : ℝ) (m : Measurable τ) :
    Known fun x => τ x ∈ (R x).pointBad e u := by
  let t x := min (R x).P.s (max (τ x) 0)
  have me : Measurable t := b.clock.min (m.max measurable_const)
  have live (x) : t x ∈ (R x).P.J := by
    unfold t; rw [max_comm];exact (R x).liveTime_mem _
  exact Known.lt ((measurable_const (a:=(A.n:ℝ)^(-(1:ℝ)/2+u))).mul ((b.weight e).pow_const (-(1:ℝ)/2)))
    ((b.radius e.l e.r me live).mul (b.speed e.l e.r me live))

lemma speedB (e : Edge A.n) (m : Measurable τ) :
    Known fun x => τ x ∈ (R x).speedBad e ∩ edgeSupport (R x) e := by
  have r := b.read (b.live m) (fun x => (R x).liveTime_mem (τ x))
  have v : Measurable fun x => ‖(R x).P.v e.l e.r ((R x).liveTime (τ x))‖ :=
    (((measurable_pi_apply e.l).comp r).snd.sub ((measurable_pi_apply e.r).comp r).snd).norm
  have c : Measurable fun x => (R x).Csp := by
    simp only [Csp,Cvel,b.settings]
    exact measurable_const
  refine ((Known.lt c v).both (spanTime b e m)).congr fun x => ?_
  have j (a : τ x ∈ edgeSupport (R x) e) : (R x).liveTime (τ x) = max (τ x) 0 := by
    rw [liveTime,max_comm]; exact min_eq_right (max_le a.2 (R x).P.origin)
  exact ⟨fun ⟨h,k⟩ => ⟨by rw [j k] at h;exact h,k⟩,fun ⟨h,k⟩ => ⟨by rw [j k];exact h,k⟩⟩

lemma widthB (e : Edge A.n) : Measurable fun x => (R x).G.h e :=
  (b.least e).div (b.scale e)

lemma centreB (e : Edge A.n) (u : ℝ) (m : Measurable τ) :
    Known fun x => τ x ∈ centreBad (R x) e u :=
  Known.lt ((measurable_const (a:=(A.n:ℝ)^u)).mul (widthB b e)) (m.sub (b.minimumTime e)).abs

lemma recentB (e : Edge A.n) (m : Measurable τ) :
    Known fun x => τ x ∈ recentBad (R x) e :=
  Known.lt (measurable_const (a:=(A.n:ℝ)^(-(3/100:ℝ)))) (m.sub (b.centre e)).abs

lemma recentFlag (e : Edge A.n) :
    Known fun x => (R x).G.recent (R x).L e ∧ (R x).N ^ (-(R x).L.a / 2) < (R x).G.star e := by
  simp only [Trial.L,b.settings]
  exact ((Known.le (b.weight e) (measurable_const (a:=(A.n:ℝ)^(4*s.test.sigma)))).both
    (Known.le (b.spread e) (measurable_const (a:=(A.n:ℝ)^(-(1/1000:ℝ)))))).both
    (Known.lt (measurable_const (a:=(A.n:ℝ)^(-s.test.a/2))) (startB b e))

lemma iso (e : Edge A.n) : Known fun x => (R x).G.isolated (R x).L e := by
  simp only [Trial.L,b.settings]
  exact isolatedB b e s.test

lemma edgeB (e : Edge A.n) (u : ℝ) (m : Measurable τ) :
    Known fun x => τ x ∈ edgeException (R x) e u := by
  have h := Known.le (b.weight e) (measurable_const (a:=(A.n:ℝ)^(7/10:ℝ)))
  have c := (iso b e).both (Known.le (measurable_const (a:=(A.n:ℝ)^(-(1:ℝ)/10))) (b.weight e))
  have d : Known fun x => τ x ∈ (∅ : Set ℝ) := Known.const False
  exact ((((spanTime b e m).neg.either (pointB b e u m)).either
    (h.branch (speedB b e m) d)).either (c.branch (centreB b e u m) d)).either
      ((recentFlag b e).branch (recentB b e m) d)

end
end NewtonI.Plain


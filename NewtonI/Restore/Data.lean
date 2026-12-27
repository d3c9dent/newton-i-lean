import NewtonI.Restore.Shear

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (stepTime length count_trail change_cost duration_cost linkAt no_repeat)
variable {L : Layout H.verts} {C U M s₀ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size

lemma Route.away (g : Route bg P Q p u L U M) : Away P Q p u := by
  intro i j e n
  have hh : H.Adj i j := deleteEdges_le _ e
  exact ⟨g.stamp (x:=i) (y:=j) hh,by simpa only [atEdge,ite_eq_right n] using g.fixed i j e⟩

lemma Route.joint (g : Route bg P Q p u L U M) (i j : H.verts) (e : p.M.Adj i j) :
    ∃ t ∈ P.commonSet Q, rel P Q i.val j.val t = 0 := by
  have hh : H.Adj i j := deleteEdges_le _ (g.sub e)
  exact ⟨_,g.landing (x:=i) (y':=j) hh,g.fixed i j (g.sub e)⟩

lemma pair_low (a : Ready P ch Mp C₀ p l u t₀) (i j : H.verts) (e : p.M.Adj i j) :
    Slow.Small P (P.label s(i.val,j.val)) (pinLevels bg (p.i+1)) := by
  rw [a.script.valid.2.2.1] at e
  exact ⟨a.stop,pinPairs_fuse P bg h₀ a.choice H p.i i j e,e.2.2⟩

theorem local_of_ready (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (g : ReadSame P Q (gaugeAt p l u t₀) x)
    (cells : Cells P Q p) (angles : SameAngles P Q bg p (remaining p))
    (h : Slow.charge bg A) (rows : Inputs P Q d D) (held : Held P Q H.verts Y)
    (hd : 2*eps bg err ≤ d) (rule : ∀ j < (stages bg), pinB bg p.i j ≤ d)
    (rate : AtRate bg p l d) (room : under bg p P.N Y ≤ D) :
    LocalData P Q bg p l u d D Y := by
  have m := h.2.2.2
  have r := route_of_ready a b g
  refine ⟨⟨rows,a.script,b.script,a.est b s m,angles,r.away,held,rule,rate,room⟩,h,
    a.facts s m p.i a.script.valid.1,b.facts s m p.i b.script.valid.1,a.atTime,b.atTime,
    cells,pair_low a,?_,r.joint,border a hd,border b hd⟩
  intro i j e
  exact pair_low b i j e
end
end NewtonI.Restore



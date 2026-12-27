import NewtonI.Coarse.Stage

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ}
variable (env : Stage ch Mp C₀ A B data) (sc : Scheme bg h₀ p q x d)

lemma planted (away : Away o x) (tree : q.tree.IsTree) (b : Ed q → RoughPin) (z : PhasePoint) :
    IndexFit o (observedTimes b) (observedData b z) (plant tree away b) :=
  fun j => plant_at tree away b j

namespace Stage
include env sc
theorem single (away : Away o x) (law : Chargeable B τ tag ν) (me : MeasurableSet E)
    (c : AdmitsPins ch Mp C₀ p l o x use B.Tbar d anchor E (OneTest bg o tree)) :
    ((Measure.pi ν).prod volume) E ≤ price B.M τ A.n H.edgeSet.ncard 1 (taxes tag id) := by
  refine env.certified.one (anchor:=anchor) tree sc.within away law me ?_
  intro b z f
  obtain ⟨P,t₀,a,u,w,m⟩ := c b z f
  obtain ⟨σ,h⟩ := getMarks P o
  refine ⟨σ,u,w,m.1,m.2.1,?_⟩
  have live := m.live h x (except x) (fun v => lt_of_not_ge ((long_away tree x u w).not.mp v))
  exact env.place sc a away _ live (fun _ _ g => g.2) (planted away tree b z)
    (plant_zero tree away b)

theorem multiple (away : Away o x) (law : Chargeable B τ tag ν) (me : MeasurableSet E)
    (hr : 1 ≤ r) (c : AdmitsPins ch Mp C₀ p l o x use B.Tbar d anchor E
      (fun P v => Several P bg tree v r M₀)) :
    ((Measure.pi ν).prod volume) E ≤ price B.M τ A.n H.edgeSet.ncard r (taxes tag id) := by
  refine env.certified.many (M₀:=M₀) (anchor:=anchor) tree sc.within away hr law me ?_
  intro b z f
  obtain ⟨P,t₀,a,lm,J,S,k,present,check⟩ := c b z f
  obtain ⟨σ,h⟩ := getMarks P o
  have packed : Packed tree r M₀ J := ⟨hr,k,localGraph P H,local_fan H lm,present⟩
  refine ⟨σ,J,S,packed,?_⟩
  have live : (manyDesk tree x σ J).live P bg o (observedTimes b) :=
    ⟨h,fun i j m => ⟨live_edge (present _ m),fun sz => cycle_checked o _
      (present _ m) (check i j m sz)⟩⟩
  exact env.place sc a away _ live (fun _ _ g => g) (planted away tree b z)
    (plant_zero tree away b)
end Stage

end
end NewtonI.Coarse

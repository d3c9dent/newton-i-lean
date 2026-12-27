import NewtonI.Coarse.Seed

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

include env sc in
theorem Stage.section_bound (away : Away o x) (law : Chargeable B τ tag ν)
    (r : x ∈ J.verts) (st : SeedTree q J) {F : Set (Subtype (outside J) → RoughPin)}
    (u : SectionPins ch Mp C₀ p l o x use B.Tbar d tree J b₁₀ z₄ s₁ F) :
    Measure.pi (fun y : Subtype (outside J) => ν (freeEdge tree x r y)) F ≤
      price B.M τ A.n H.edgeSet.ncard 1 (taxes tag (freeEdge tree x r)) := by
  rcases F.eq_empty_or_nonempty with eq|⟨i,hi⟩
  · rw [eq,measure_empty];exact bot_le
  obtain ⟨P,t₀,v,h⟩ := u i hi
  have w := h.1.held tree st
  refine env.certified.conditional (a:=b₁₀) (s₁:=s₁) (z₄:=z₄) r sc.within w law ?_
  intro i hi
  obtain ⟨Q,t₁,v,gr,y,z,one,n⟩ := u i hi
  obtain ⟨σ,h⟩ := getMarks Q o
  have a := gr.stable sc.within r h
  have k := one.live h x (outside J) (w.short_out one.1 one.2.1 n)
  exact ⟨σ,y,z,one.1,one.2.1,n,a,env.place sc v away _ k (fun _ _ b => b.2)
    (fixed_fit o _ z₄) (fixed_zero tree r b₁₀ i)⟩

end
end NewtonI.Coarse

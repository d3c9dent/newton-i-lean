import NewtonI.Coarse.Meeting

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
variable (c₀ : Bounds bg h₀ C₀ A.n B D)
  (h : Marks P o σ) (fit : IndexFit o v z₂ g) (base : g x = 0)
  (fld : Field A B D) (hr : (lay p l q v t₀).anchor x ∈ B.interval)

variable {board : Desk q x}

def Desk.live (j : Desk q x) (P : Trial A) (bg : Physical.Background)
    (o : Orientation q) (v : Times q) :=
  Marks P o j.marks ∧ ∀ a b, j.ask a b →
    Live P a b ∧ (j.short a b → Checks P bg o j.tree v a b)

include r₁ in
theorem View.certify (v₀ : board.live P bg o v)
    (u : ∀ a b, board.short a b → chordCycleLen q.tree s(a,b) ≤ 300) :
    board.sound :=
  ⟨r₁.pattern v₀.1, fun a b h t =>
    r₁.one v₀.1 board.tree ((v₀.2 _ _ h).2 t) (u a b t)⟩

include r₁ rel c₀ fit base fld in
theorem View.event (away : Away o x) (v₀ : board.live P bg o v) :
    g ∈ board.event B D
      (image39 B D board g ((lay p l q v t₀).anchor x) z₂.2) := by
  rw [image39_eq B D board g (r₁.in_span x)]
  have c := r₁.global_test rel c₀ v₀.1 fit base fld (r₁.in_span x) board.tree away
  have run := r₁.playing rel fld board.tree away v₀.1 fit (r₁.in_span x)
  refine ⟨c,fun a b l => ?_⟩
  obtain ⟨u,h⟩ := v₀.2 _ _ l
  obtain ⟨t,k,bnd⟩ := Played.meet r₁ run rel c₀ u
  have kt : t ∈ Icc 0 B.T := ⟨k.1,k.2.trans (P.P.duration.trans_eq r₁.time.symm)⟩
  refine ⟨⟨t,kt,bnd⟩,fun m =>
    ⟨fun y _ => (c y).1,fun _ _ y _ => (c y).1,fun y _ => (c y).2.2,
      ?_,t,kt,bnd,fun y z on₁ => ?_⟩⟩
  · intro y i
    obtain ⟨j,u,rfl⟩ := away.uses board.tree y i
    rw [fit]
    exact r₁.shifted rel c₀ (h m j u).1 (h m j u).2
  exact Played.apart r₁ run rel c₀ v₀.1 fit away board.tree _ _ on₁.1 k

end
end NewtonI.Coarse
